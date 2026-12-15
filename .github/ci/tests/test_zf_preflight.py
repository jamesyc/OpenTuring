"""Exercise both standalone ZF checkers, not a Lean build or Comparator run."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
ENGINE = "scripts/zf_preflight.py"
PAIRS = (("ZF207", "ZF209"), ("ZF209", "ZF207"))


class ZFPreflightTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cache = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cache.cleanup)
        cls.python = [sys.executable, "-I", "-O", "-X", f"pycache_prefix={cache.name}"]

    def test_standalone_copies_match(self):
        canonical = ROOT / "ZF207" / ENGINE
        mirror = ROOT / "ZF209" / ENGINE
        self.assertFalse(canonical.is_symlink() or mirror.is_symlink())
        self.assertEqual(canonical.read_bytes(), mirror.read_bytes())

    def fixture(self, machine):
        # Real literal, Challenge, comparator and audit; omit the large proof tree.
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        package = Path(temp.name) / "standalone"
        for name in ("check.py", ENGINE, f"data/{machine.lower()}.tm",
                     "ProofSources/Challenge.lean", "comparator.json", "Audit.lean"):
            (package / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / machine / name, package / name)
        (package / "ProofSources/Solution.lean").write_text("module\nimport Helper\n")
        (package / "ProofSources/Helper.lean").write_text("module\nimport Std\n")
        (package / "Vendor/Foundation").mkdir(parents=True)
        (package / "provenance").mkdir()
        (package / "VENDORED_FOUNDATION_HASHES.json").write_text("{}")
        (package / "provenance/FOUNDATION_PATCHES.json").write_text("{}")
        (package / "provenance/FOUNDATION_FROM_PA196.json").write_text('{"files": {}}')
        return package

    def check_cli(self, package, *args, error=None):
        result = subprocess.run([*self.python, package / "check.py", *args],
                                cwd=package.parent, capture_output=True, text=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("PASS:", result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)

    def test_machine_pins_and_import_boundary(self):
        for machine, other in PAIRS:
            with self.subTest(machine=machine):
                package = self.fixture(machine)
                self.check_cli(package)
                table = package / f"data/{machine.lower()}.tm"
                shutil.copyfile(ROOT / other / f"data/{other.lower()}.tm", table)
                self.check_cli(package, error=f"{machine} machine bytes changed")
                shutil.copyfile(ROOT / machine / "data" / table.name, table)
                challenge = package / "ProofSources/Challenge.lean"
                original = challenge.read_text()
                challenge.write_text(original.replace("some (true,", "some (false,", 1))
                self.check_cli(package, error="Challenge table differs")
                challenge.write_text(original)
                shutil.copyfile(ROOT / other / "comparator.json", package / "comparator.json")
                self.check_cli(package, error="Compared statement changed")
                shutil.copyfile(ROOT / machine / "comparator.json", package / "comparator.json")
                (package / "ProofSources/Helper.lean").write_text("module\nimport Challenge\n")
                self.check_cli(package, error="Solution imports the Challenge placeholder")

    def test_synthetic_axiom_reports(self):
        for machine, other in PAIRS:
            with self.subTest(machine=machine):
                package = self.fixture(machine)
                names = re.findall(r"^#print axioms (\S+)", (package / "Audit.lean").read_text(), re.M)
                report = package / "audit.log"
                reports = [f"'{name}' depends on axioms: [propext,\n Quot.sound]\n" for name in names]
                reports[0] = f"'{names[0]}' does not depend on any axioms\n"
                log = "".join(reports)
                report.write_text(log)
                self.check_cli(package, "--audit", report)
                report.write_text(log.replace("propext", "sorryAx", 1))
                self.check_cli(package, "--audit", report, error="Unexpected axioms")
                report.write_text("".join(reports[1:]))
                self.check_cli(package, "--audit", report, error="Missing axiom report")
                report.write_text(log + reports[-1].replace("propext", "sorryAx"))
                self.check_cli(package, "--audit", report, error="Duplicate axiom report")
                report.write_text(log)
                shutil.copyfile(ROOT / other / "comparator.json", package / "comparator.json")
                self.check_cli(package, "--audit", report, error="Compared statement changed")

    def test_appendix_fits_without_dropping_rows(self):
        machine = ROOT / "ZF207"
        with tempfile.TemporaryDirectory() as work:
            table = Path(work) / "candidate.tm"
            output = Path(work) / "table.tex"
            command = [*self.python, machine / "scripts/machine_table.py", table, output]
            shutil.copyfile(machine / "data/zf207.tm", table)
            subprocess.run(command, capture_output=True, check=True)
            original = (machine / "paper/machine-table.tex").read_bytes()
            self.assertEqual(output.read_bytes(), original)
            for text, error in (
                ("0 0 1 R 1\n", "one transition per bit"),
                ("0 0 1 R 1\n0 1 1 R 1\n0 0 1 R 2\n", "Duplicate transition"),
                ("".join(f"{q} {b} 1 R 1\n" for q in range(211) for b in (0, 1)), "exceeds"),
            ):
                with self.subTest(error=error):
                    table.write_text(text)
                    result = subprocess.run(command, text=True, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(error, result.stderr)
                    self.assertEqual(output.read_bytes(), original)
