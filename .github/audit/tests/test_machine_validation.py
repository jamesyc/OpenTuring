"""The standalone source checks must not disappear under python -O."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


REPO = Path(__file__).resolve().parents[3]


class MachineValidationTests(unittest.TestCase):
    def test_i0451_check_rejects_stale_generated_lean_in_optimized_python(self):
        source = REPO / "I0-451"
        if not source.is_dir():
            self.skipTest("Library-only exports do not include this standalone package")
        paths = (
            "scripts/gen_tables.py",
            "data/final-451.named.tm",
            "data/zf-berkeley-451.tm",
            "ProofSources/Challenge.lean",
            "ProofSources/I0451/Tables.lean",
            "ProofSources/I0451/Machine.lean",
            "ProofSources/I0451/Logic/NamedProofs.lean",
            "ProofSources/I0451/Logic/CloseNamed.lean",
            "ProofSources/I0451/Standalone/ArithmeticSyntax.lean",
            "ProofSources/I0451/Standalone/SetModel.lean",
            "ProofSources/I0451/Standalone/Statement.lean",
        )
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory)
            for relative in paths:
                copy = project / relative
                copy.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source / relative, copy)
            cmd = [sys.executable, "-I", "-O", "scripts/gen_tables.py", "--check"]
            good = subprocess.run(cmd, cwd=project, capture_output=True, text=True, check=False)
            self.assertEqual(good.returncode, 0, good.stderr)
            output = project / "ProofSources/I0451/Tables.lean"
            output.write_text(output.read_text(encoding="utf-8") + "\n-- stale\n", encoding="utf-8")
            bad = subprocess.run(cmd, cwd=project, capture_output=True, text=True, check=False)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("Stale generated file:", bad.stderr)
            self.assertIn("I0451/Tables.lean", bad.stderr)


if __name__ == "__main__":
    unittest.main()
