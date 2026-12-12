"""The command-line tools should support the same exact inputs as the proofs."""
from __future__ import annotations

from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
from unittest import TestCase, mock

from scripts import codes, criterion


class CommandLines(TestCase):
    def invoke(self, module, *args: str) -> str:
        out = StringIO()
        with mock.patch("sys.argv", [module.__name__, *args]), redirect_stdout(out):
            module.main()
        return out.getvalue()

    def test_large_prefix(self):
        # Crossing Python's default 4300 decimal digit limit must not affect
        # binary-prefix input, calculation or display.
        n = 16384
        for module in (criterion, codes):
            for source in [("--rational", "2"), ("--prefix", hex(2 << n))]:
                msg = self.invoke(module, "--bits", str(n), *source)
                self.assertIn(f"z = {hex(2 << n)}, sign bit = 0", msg)
                self.assertIn("Order 1, coefficients (2,) / 1", msg)

    def test_read_prefix(self):
        for module in (criterion, codes):
            msg = self.invoke(module, "--bits", "8", "--phi", "--negative")
            for z in ("00414", "0x19e", "0b110011110"):
                self.assertEqual(self.invoke(module, "--bits", "8", "--prefix", z, "--negative"), msg)

    def test_reject_zero_denominator(self):
        for module in (criterion, codes):
            with self.assertRaises(SystemExit) as error, redirect_stderr(StringIO()):
                self.invoke(module, "--rational", "1/0")
            self.assertEqual(error.exception.code, 2)
