"""Test the CLI assertion guards without executing any finite calculations.

Run directly: python -B test_cli_assertions.py
"""

import ast
from pathlib import Path
import unittest


CASES = (
    ("coarse.py", "verify"),
    ("fine_checks.py", "switch_test"),
)


class EnteredCalculation(Exception):
    pass


def execute_entry(source, first_call, optimize):
    """Compile only the real entrypoint, stopping before its first calculation."""
    tree = ast.parse(source)
    entry, = (
        node
        for node in tree.body
        if isinstance(node, ast.If)
        and isinstance(node.test, ast.Compare)
        and isinstance(node.test.left, ast.Name)
        and node.test.left.id == "__name__"
        and isinstance(node.test.comparators[0], ast.Constant)
        and node.test.comparators[0].value == "__main__"
    )

    def stop(*args, **kwargs):
        raise EnteredCalculation

    code = compile(ast.Module(body=[entry], type_ignores=[]),
                   "<verifier entrypoint>", "exec", optimize=optimize)
    exec(code, {"__name__": "__main__", first_call: stop})


class CliAssertionTests(unittest.TestCase):
    def test_normal_mode_preserves_first_calculation(self):
        for filename, first_call in CASES:
            with self.subTest(filename=filename):
                source = Path(__file__).with_name(filename).read_text(encoding="utf-8")
                with self.assertRaises(EnteredCalculation):
                    execute_entry(source, first_call, optimize=0)

    def test_optimized_mode_rejects_before_calculation(self):
        for filename, first_call in CASES:
            for optimize in (1, 2):
                with self.subTest(filename=filename, optimize=optimize):
                    source = Path(__file__).with_name(filename).read_text(encoding="utf-8")
                    with self.assertRaisesRegex(SystemExit, "Run without -O"):
                        execute_entry(source, first_call, optimize=optimize)


if __name__ == "__main__":
    unittest.main()
