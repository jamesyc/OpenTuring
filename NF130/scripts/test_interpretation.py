"""Negative controls for full calibration. No Lean or archive required."""
import os
import subprocess
import sys
import unittest

from interpretation import ROOT, check_report


class ReplayTest(unittest.TestCase):
    def test_bad_archive_fails_before_build(self):
        for args in ([], ["README.md", "--logic-only"], ["README.md/missing"], ["README.md"]):
            with self.subTest(args=args):
                result = subprocess.run([sys.executable, "-B", "scripts/check-full.py", *args],
                                        cwd=ROOT, text=True, capture_output=True,
                                        env={**os.environ, "PATH": os.devnull})
                self.assertEqual(result.returncode, 2)
                self.assertIn("check-full.py: error:", result.stderr)

    def test_endpoint_audit(self):
        names = ["NF130Bridge.generated_iff_refutable", "NF130.halting_iff_refutable",
                 "NF130.nonhalting_iff_consistent"]
        rows = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                for name in names]
        report = "".join(rows)
        check_report(report, names)
        for bad in (report.removeprefix(rows[0]), report + rows[1],
                    report.replace("Quot.sound", "sorryAx", 1)):
            with self.assertRaises(ValueError):
                check_report(bad, names)


if __name__ == "__main__":
    unittest.main()
