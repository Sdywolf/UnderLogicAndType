from dataclasses import dataclass
from typing import TypeAlias

import z3


@dataclass(frozen=True)
class Literal:
    value: int | bool


@dataclass(frozen=True)
class Variable:
    name: str


@dataclass(frozen=True)
class Primitive:
    operator: str
    arguments: tuple["Expression", ...]


@dataclass(frozen=True)
class Let:
    name: str
    bound: "Expression"
    body: "Expression"


@dataclass(frozen=True)
class Conditional:
    condition: "Expression"
    positive: "Expression"
    negative: "Expression"


@dataclass(frozen=True)
class Call:
    function: str
    arguments: tuple["Expression", ...]


Expression: TypeAlias = Literal | Variable | Primitive | Let | Conditional | Call


@dataclass(frozen=True)
class Refinement:
    base: str
    predicate: Expression
    padding: frozenset[str] = frozenset()


@dataclass(frozen=True)
class Dot:
    observed: frozenset[str]
    body: "ResultType"


@dataclass(frozen=True)
class Persistent:
    body: "ResultType"


ResultType: TypeAlias = Refinement | Dot | Persistent


@dataclass(frozen=True)
class Function:
    name: str
    parameters: tuple[tuple[str, str], ...]
    result: str
    body: Expression


@dataclass(frozen=True)
class Verdict:
    accepted: bool
    unary_valid: bool
    relational_valid: bool
    counterexamples: dict
    formulae: dict[str, str]


def free_variables(expression: Expression) -> frozenset[str]:
    match expression:
        case Literal():
            return frozenset()
        case Variable(name):
            return frozenset({name})
        case Primitive(_, arguments) | Call(_, arguments):
            return frozenset().union(*(free_variables(a) for a in arguments))
        case Let(name, bound, body):
            return free_variables(bound) | (free_variables(body) - {name})
        case Conditional(condition, positive, negative):
            return free_variables(condition) | free_variables(positive) | free_variables(negative)
    raise TypeError(f"未知 Expression：{expression!r}")


def support(result_type: ResultType) -> frozenset[str]:
    match result_type:
        case Refinement(_, predicate, padding):
            return (free_variables(predicate) | padding) - {"nu"}
        case Dot(observed, body):
            return observed | support(body)
        case Persistent(body):
            return support(body)
    raise TypeError(f"未知 ResultType：{result_type!r}")


def base_type(result_type: ResultType) -> str:
    match result_type:
        case Refinement(base, _, _):
            sort(base)
            return base
        case Dot(_, body) | Persistent(body):
            return base_type(body)
    raise TypeError(f"未知 ResultType：{result_type!r}")


def sort(base: str) -> z3.SortRef:
    if base == "int":
        return z3.IntSort()
    if base == "bool":
        return z3.BoolSort()
    raise TypeError(f"不支持的基本类型：{base}")


def expect(value: z3.ExprRef, base: str) -> None:
    if value.sort() != sort(base):
        raise TypeError(f"要求 {base}，实际得到 {value.sort()}")


def equal_on(names, left, right):
    return z3.And(*(left[name] == right[name] for name in sorted(names)))


class Checker:
    def __init__(self, definitions: tuple[Function, ...] = ()):
        self.definitions = {function.name: function for function in definitions}
        if len(self.definitions) != len(definitions):
            raise ValueError("函数名称重复")
        self.compiled = {}
        self.active = set()
        for name in self.definitions:
            self.compile_function(name)

    def compile_function(self, name):
        if name in self.active:
            raise ValueError(f"调用图包含递归：{name}")
        if name in self.compiled:
            return self.compiled[name]
        function = self.definitions[name]
        names = [name for name, _ in function.parameters]
        if len(set(names)) != len(names) or "nu" in names:
            raise ValueError("参数重复或使用了保留名称 nu")
        parameters = tuple(z3.FreshConst(sort(base), prefix=name) for name, base in function.parameters)
        self.active.add(name)
        result = self.symbolic(function.body, dict(zip(names, parameters)))
        expect(result, function.result)
        self.active.remove(name)
        self.compiled[name] = (parameters, result)
        return parameters, result

    def symbolic(self, expression, environment, logical=False):
        match expression:
            case Literal(value):
                if type(value) is bool:
                    return z3.BoolVal(value)
                if type(value) is int:
                    return z3.IntVal(value)
                raise TypeError("Literal 只接受整数或布尔值")
            case Variable(name):
                return environment[name]
            case Let(name, bound, body):
                if logical:
                    raise TypeError("qualifier 中的 let 不属于本检查片段")
                value = self.symbolic(bound, environment)
                return self.symbolic(body, environment | {name: value})
            case Conditional(condition, positive, negative):
                test = self.symbolic(condition, environment, logical)
                expect(test, "bool")
                yes = self.symbolic(positive, environment, logical)
                no = self.symbolic(negative, environment, logical)
                if yes.sort() != no.sort():
                    raise TypeError("条件分支的基本类型不同")
                return z3.If(test, yes, no)
            case Call(name, arguments):
                if logical:
                    raise TypeError("qualifier 中的函数调用不属于本检查片段")
                parameters, body = self.compile_function(name)
                if len(arguments) != len(parameters):
                    raise TypeError("函数参数数量不匹配")
                values = tuple(self.symbolic(a, environment) for a in arguments)
                if any(p.sort() != v.sort() for p, v in zip(parameters, values)):
                    raise TypeError("函数实参的基本类型不匹配")
                return z3.substitute(body, *zip(parameters, values)) if parameters else body
            case Primitive(operator, arguments):
                values = tuple(self.symbolic(a, environment, logical) for a in arguments)
                if operator == "not" and len(values) == 1:
                    expect(values[0], "bool")
                    return z3.Not(values[0])
                if len(values) != 2:
                    raise TypeError("二元运算要求两个参数")
                left, right = values
                if operator in ("and", "or"):
                    expect(left, "bool")
                    expect(right, "bool")
                    return z3.And(left, right) if operator == "and" else z3.Or(left, right)
                if operator == "==":
                    if left.sort() != right.sort():
                        raise TypeError("等式两侧的基本类型不同")
                    return left == right
                expect(left, "int")
                expect(right, "int")
                if operator == "+":
                    return left + right
                if operator == "-":
                    return left - right
                if operator == "*":
                    if not any(isinstance(a, Literal) and type(a.value) is int for a in arguments):
                        raise ValueError("变量乘法超出线性整数片段")
                    return left * right
                if operator == "<":
                    return left < right
                if operator == "<=":
                    return left <= right
                if operator == ">":
                    return left > right
                if operator == ">=":
                    return left >= right
                raise ValueError(f"不支持的运算：{operator}")
        raise TypeError(f"未知 Expression：{expression!r}")

    def translate(self, result_type, left, value_left, right, value_right):
        missing = support(result_type) - left.keys()
        if missing:
            raise ValueError(f"类型包含未绑定变量：{sorted(missing)}")
        expect(value_left, base_type(result_type))
        expect(value_right, base_type(result_type))
        match result_type:
            case Refinement(_, predicate, _):
                unary_left = self.symbolic(predicate, left | {"nu": value_left}, logical=True)
                unary_right = self.symbolic(predicate, right | {"nu": value_right}, logical=True)
                expect(unary_left, "bool")
                expect(unary_right, "bool")
                return unary_left, unary_right, z3.BoolVal(True)
            case Dot(observed, body):
                unary_left, unary_right, relation = self.translate(body, left, value_left, right, value_right)
                return unary_left, unary_right, z3.Implies(equal_on(observed, left, right), relation)
            case Persistent(body):
                unary_left, unary_right, _ = self.translate(body, left, value_left, right, value_right)
                relation = z3.And(equal_on(support(body), left, right), value_left == value_right)
                return unary_left, unary_right, relation
        raise TypeError(f"未知 ResultType：{result_type!r}")

    def check(self, bindings, expression, target):
        left, right = {}, {}
        unary_left, unary_right, relations = [], [], []
        for name, result_type in bindings:
            if name in left or name == "nu":
                raise ValueError("上下文绑定重复或使用了保留名称 nu")
            value_left = z3.FreshConst(sort(base_type(result_type)), prefix=f"{name}_1")
            value_right = z3.FreshConst(sort(base_type(result_type)), prefix=f"{name}_2")
            u1, u2, relation = self.translate(result_type, left, value_left, right, value_right)
            unary_left.append(u1)
            unary_right.append(u2)
            relations.append(relation)
            left[name], right[name] = value_left, value_right
        result_left = self.symbolic(expression, left)
        result_right = self.symbolic(expression, right)
        goal_left, _, goal_relation = self.translate(target, left, result_left, right, result_right)
        violations = {
            "unary": z3.And(*unary_left, z3.Not(goal_left)),
            "relational": z3.And(*unary_left, *unary_right, *relations, z3.Not(goal_relation)),
        }
        valid, counterexamples, formulae = {}, {}, {}
        for name, violation in violations.items():
            formulae[name] = violation.sexpr()
            solver = z3.SolverFor("QF_LIA")
            solver.add(violation)
            status = solver.check()
            if status == z3.unknown:
                raise RuntimeError(f"求解器未完成判定：{solver.reason_unknown()}")
            valid[name] = status == z3.unsat
            if status == z3.sat:
                model = solver.model()
                counterexamples[name] = {
                    "input_1": {key: str(model.eval(value, model_completion=True)) for key, value in left.items()},
                    "input_2": {key: str(model.eval(value, model_completion=True)) for key, value in right.items()},
                    "result_1": str(model.eval(result_left, model_completion=True)),
                    "result_2": str(model.eval(result_right, model_completion=True)),
                }
        return Verdict(all(valid.values()), valid["unary"], valid["relational"], counterexamples, formulae)
