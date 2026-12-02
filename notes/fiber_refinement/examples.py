from dataclasses import dataclass

from checker import (
    Call, Checker, Conditional, Dot, Expression, Function, Let, Literal,
    Persistent, Primitive, Refinement, ResultType, Variable,
)


def operation(name, *arguments):
    return Primitive(name, tuple(arguments))


O = Refinement("int", Literal(True))
LOW = Persistent(O)
NI_L = Dot(frozenset({"l"}), LOW)
H, L, NU = Variable("h"), Variable("l"), Variable("nu")
INPUTS = (("h", O), ("l", O))
ID = Function("id", (("x", "int"),), "int", Variable("x"))
DOUBLE = Function("double", (("x", "int"),), "int", operation("*", Literal(2), Variable("x")))


@dataclass(frozen=True)
class Example:
    name: str
    bindings: tuple[tuple[str, ResultType], ...]
    expression: Expression
    target: ResultType
    expected: bool


def example_cases():
    condition = operation(">", H, Literal(0))
    first_if = Conditional(condition, operation("*", Literal(2), L), L)
    secure = Let(
        "o", first_if,
        Conditional(operation("<=", H, Literal(0)), operation("+", Variable("o"), L), Variable("o")),
    )
    return (
        Example("inc", (("x", Refinement("int", operation(">=", NU, Literal(0)))),),
                operation("+", Variable("x"), Literal(1)), Refinement("int", operation(">", NU, Literal(0))), True),
        Example("id_conditional", INPUTS, Conditional(condition, L, Call("id", (L,))), NI_L, True),
        Example("secure", INPUTS, secure, NI_L, True),
        Example("first_if", INPUTS, first_if, NI_L, False),
        Example("secret_branch_constants", INPUTS, Conditional(condition, Literal(0), Literal(1)), NI_L, False),
        Example("algebraic_cancellation", INPUTS, operation("-", H, H), LOW, True),
        Example("public_result", INPUTS, Call("double", (L,)), NI_L, True),
        Example("public_result_global_low", INPUTS, Call("double", (L,)), LOW, False),
        Example("dot_before_persistent", INPUTS, Literal(0), Dot(frozenset({"l"}), LOW), True),
        Example("persistent_before_dot", INPUTS, Literal(0), Persistent(Dot(frozenset({"l"}), O)), False),
        Example("nested_dot", INPUTS, H, Dot(frozenset({"l"}), Dot(frozenset({"h"}), LOW)), True),
        Example("conditional_input_assumption", (("l", O), ("x", NI_L)), Variable("x"), NI_L, True),
        Example("conditional_input_global_low", (("l", O), ("x", NI_L)), Variable("x"), LOW, False),
        Example("persistent_inputs", (("x", LOW), ("y", LOW)), operation("+", Variable("x"), Variable("y")), LOW, True),
        Example("single_reachable_branch", (("h", Refinement("int", operation("<=", NU, Literal(0)))), ("l", O)),
                first_if, NI_L, True),
        Example("singleton_public_input", (("h", O), ("l", Refinement("int", operation("==", NU, Literal(3))))),
                Call("double", (L,)), LOW, True),
        Example("support_padding", INPUTS, Literal(0), Persistent(Refinement("int", Literal(True), frozenset({"l"}))), False),
    )


def run_examples():
    checker = Checker((ID, DOUBLE))
    report = []
    for example in example_cases():
        result = checker.check(example.bindings, example.expression, example.target)
        assert result.accepted == example.expected, (example.name, result)
        report.append({
            "name": example.name,
            "accepted": result.accepted,
            "unary_valid": result.unary_valid,
            "relational_valid": result.relational_valid,
            "counterexamples": result.counterexamples,
        })
    return report


if __name__ == "__main__":
    import json

    print(json.dumps(run_examples(), ensure_ascii=False, indent=2))
