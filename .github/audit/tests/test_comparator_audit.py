"""Regression tests for the portable, fail-closed Comparator axiom audit."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

from check_comparator_audit import validate


AUDIT = Path(__file__).resolve().parents[1] / "check_comparator_audit.py"
REPO = AUDIT.parents[2]
STANDALONE_PROJECTS = {
    "I0-451": "I0451.Standalone.exact451Claim",
    "I0-469": "PalomarI0469.Standalone.exactClaim",
    "I3-334": "PalomarI3334.exactClaim",
    "I3-380": "PalomarI3380.exactClaim",
}

CONFIG = {
    "theorem_names": ["Obligation.proof"],
    "definition_names": ["Obligation.statement"],
    "permitted_axioms": ["propext", "Quot.sound"],
}

SOURCE = """module
import Solution

#print axioms Obligation.proof
#print axioms Obligation.statement
#print axioms Obligation.aux' -- extra intermediate needs an audit too
"""

DEPENDENCY = "'Obligation.proof' depends on axioms: [propext, Quot.sound]"
RECORDS = [
    DEPENDENCY,
    "'Obligation.statement' does not depend on any axioms",
    "'Obligation.aux'' does not depend on any axioms",
]


class AxiomAuditTests(unittest.TestCase):
    def test_reports_require_exactly_the_configured_and_extra_declarations(self):
        validate(CONFIG, SOURCE, "\n".join(RECORDS))
        with self.assertRaisesRegex(ValueError, r"Missing axiom reports: Obligation.aux'"):
            validate(CONFIG, SOURCE, "\n".join(RECORDS[:-1]))
        with self.assertRaisesRegex(ValueError, "Unexpected axiom reports: Unlisted"):
            validate(CONFIG, SOURCE,
                     "\n".join([*RECORDS, "'Unlisted' does not depend on any axioms"]))
        with self.assertRaisesRegex(ValueError, "Duplicate axiom report"):
            validate(CONFIG, SOURCE, "\n".join([*RECORDS, RECORDS[0]]))
        with self.assertRaisesRegex(ValueError, "Duplicate #print axioms command"):
            validate(CONFIG, SOURCE + "#print axioms Obligation.proof\n", "\n".join(RECORDS))

    def test_malformed_records_and_policy_fail_closed(self):
        for malformed in (
            "'Obligation.proof' depends on axioms: []",
            "'Obligation.proof' depends on axioms: [propext,, Quot.sound]",
            "'Obligation.proof' depends on axioms: [propext, Quot.sound",
            "'Obligation.proof' does not depend on known axioms",
        ):
            with self.subTest(malformed=malformed), self.assertRaisesRegex(
                ValueError, "Malformed axiom report|array of names"
            ):
                validate(CONFIG, SOURCE, "\n".join([malformed, *RECORDS[1:]]))
        with self.assertRaisesRegex(ValueError, "permitted_axioms must be"):
            validate({**CONFIG, "permitted_axioms": "propext"}, SOURCE, "\n".join(RECORDS))
        with self.assertRaisesRegex(ValueError, "does not name any declarations"):
            validate({"permitted_axioms": []}, SOURCE, "\n".join(RECORDS))
        with self.assertRaisesRegex(ValueError, "Malformed #print axioms command"):
            validate(CONFIG, SOURCE + "#print axioms\n", "\n".join(RECORDS))

    def _run_standalone(self, project, variant, output):
        # Run the copy without a repository parent or resolved Lean/Python package imports.
        cmd = [sys.executable, "-I", *variant, str(project / "scripts/check_audit.py")]
        return subprocess.run(cmd, input=output, capture_output=True, text=True, check=False,
                              cwd=project)

    def test_standalone_copy_rejects_regressions_with_or_without_optimization(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory) / "isolated-machine"
            (project / "scripts").mkdir(parents=True)
            shutil.copyfile(AUDIT, project / "scripts/check_audit.py")
            (project / "comparator.json").write_text(json.dumps(CONFIG), encoding="utf-8")
            audit = project / "Audit.lean"
            for variant in ([], ["-O"]):
                audit.write_text(SOURCE, encoding="utf-8")
                good = self._run_standalone(project, variant, "\n".join(RECORDS))
                self.assertEqual(good.returncode, 0, good.stderr)
                forbidden = DEPENDENCY.replace("Quot.sound", "sorryAx")
                bad = self._run_standalone(project, variant, "\n".join([forbidden, *RECORDS[1:]]))
                self.assertNotEqual(bad.returncode, 0)
                self.assertIn("unpermitted axioms: sorryAx", bad.stderr)
                for name in ("Obligation.proof", "Obligation.statement"):
                    with self.subTest(variant=variant, missing=name):
                        audit.write_text(SOURCE.replace(f"#print axioms {name}\n", ""), encoding="utf-8")
                        missing = self._run_standalone(
                            project, variant, "\n".join(row for row in RECORDS if name not in row)
                        )
                        self.assertNotEqual(missing.returncode, 0)
                        self.assertIn(f"Audit.lean omits comparator declarations: {name}", missing.stderr)

    def test_repository_machine_copies_are_current_and_cover_the_real_configurations(self):
        if not any((REPO / machine).is_dir() for machine in STANDALONE_PROJECTS):
            self.skipTest("Library-only exports do not include these standalone packages")
        canonical = AUDIT.read_bytes()
        for machine, theorem in STANDALONE_PROJECTS.items():
            with self.subTest(machine=machine):
                project = REPO / machine
                script = project / "scripts/check_audit.py"
                self.assertEqual(
                    script.read_bytes(), canonical,
                    f"Copy {AUDIT.relative_to(REPO)} to {script.relative_to(REPO)}",
                )
                source = (project / "Audit.lean").read_text(encoding="utf-8")
                config = json.loads((project / "comparator.json").read_text(encoding="utf-8"))
                self.assertIn(theorem, config["theorem_names"])
                names = re.findall(r"^#print axioms (\S+)$", source, re.MULTILINE)
                output = "\n".join(f"'{name}' does not depend on any axioms" for name in names)
                validate(config, source, output)
                removed = source.replace(f"#print axioms {theorem}\n", "")
                short_output = "\n".join(row for row in output.splitlines() if not row.startswith(f"'{theorem}' "))
                with self.assertRaisesRegex(ValueError, "Audit.lean omits comparator declarations"):
                    validate(config, removed, short_output)


if __name__ == "__main__":
    unittest.main()
