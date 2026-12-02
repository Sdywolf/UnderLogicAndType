import unittest

from checker import Call, Checker, Conditional, Dot, Function, Literal, Refinement, Variable
from examples import H, ID, INPUTS, LOW, NI_L, O, example_cases, operation, run_examples


class CheckerTests(unittest.TestCase):
    def test_examples(self):
        self.assertEqual(len(run_examples()), 17)

    def test_leak_counterexample_contains_different_results(self):
        example = next(case for case in example_cases() if case.name == "first_if")
        result = Checker().check(example.bindings, example.expression, example.target)
        witness = result.counterexamples["relational"]
        self.assertEqual(witness["input_1"]["l"], witness["input_2"]["l"])
        self.assertNotEqual(witness["result_1"], witness["result_2"])
        for suffix in ("1", "2"):
            inputs = witness[f"input_{suffix}"]
            expected = 2 * int(inputs["l"]) if int(inputs["h"]) > 0 else int(inputs["l"])
            self.assertEqual(int(witness[f"result_{suffix}"]), expected)

    def test_unary_failure(self):
        result = Checker().check((), Literal(0), Refinement("int", operation(">", Variable("nu"), Literal(0))))
        self.assertFalse(result.unary_valid)
        self.assertTrue(result.relational_valid)

    def test_nested_dot_union(self):
        checker = Checker()
        nested = Dot(frozenset({"l"}), Dot(frozenset({"h"}), LOW))
        union = Dot(frozenset({"h", "l"}), LOW)
        self.assertTrue(checker.check(INPUTS, H, nested).accepted)
        self.assertTrue(checker.check(INPUTS, H, union).accepted)
        self.assertFalse(checker.check(INPUTS, H, NI_L).accepted)

    def test_boolean_function(self):
        identity = Function("identity_bool", (("x", "bool"),), "bool", Variable("x"))
        result = Checker((identity,)).check((), Call("identity_bool", (Literal(True),)), Refinement("bool", Variable("nu")))
        self.assertTrue(result.accepted)

    def test_let_shadowing(self):
        from checker import Let

        expression = Let("h", Literal(3), Call("id", (Variable("h"),)))
        self.assertTrue(Checker((ID,)).check(INPUTS, expression, LOW).accepted)

    def test_non_linear_program_rejected(self):
        with self.assertRaisesRegex(ValueError, "变量乘法"):
            Checker().check(INPUTS, operation("*", H, H), O)

    def test_non_linear_qualifier_rejected(self):
        predicate = operation("==", operation("*", H, H), Variable("nu"))
        with self.assertRaisesRegex(ValueError, "变量乘法"):
            Checker().check(INPUTS, H, Refinement("int", predicate))

    def test_recursive_function_rejected(self):
        recursive = Function("loop", (("x", "int"),), "int", Call("loop", (Variable("x"),)))
        with self.assertRaisesRegex(ValueError, "递归"):
            Checker((recursive,))

    def test_mutual_recursion_rejected(self):
        first = Function("f", (("x", "int"),), "int", Call("g", (Variable("x"),)))
        second = Function("g", (("x", "int"),), "int", Call("f", (Variable("x"),)))
        with self.assertRaisesRegex(ValueError, "递归"):
            Checker((first, second))

    def test_unbound_observation_rejected(self):
        with self.assertRaisesRegex(ValueError, "未绑定"):
            Checker().check(INPUTS, H, Dot(frozenset({"missing"}), LOW))

    def test_forward_type_dependency_rejected(self):
        with self.assertRaisesRegex(ValueError, "未绑定"):
            Checker().check((("x", NI_L), ("l", O)), Variable("x"), O)

    def test_basic_branch_types_checked(self):
        with self.assertRaisesRegex(TypeError, "分支"):
            Checker().check((), Conditional(Literal(True), Literal(0), Literal(False)), O)

    def test_call_argument_checked(self):
        with self.assertRaisesRegex(TypeError, "实参"):
            Checker((ID,)).check((), Call("id", (Literal(False),)), O)


if __name__ == "__main__":
    unittest.main()
