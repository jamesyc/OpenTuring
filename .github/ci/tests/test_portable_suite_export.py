"""Exercise the public test runner in source exports without checkout tools."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from test_catalog import ROOT, inventory


class PortableSuiteExport(unittest.TestCase):
    def test_library_and_machine_bundles(self):
        # No inherited project, Git, Lake, Lean or Python import paths.
        tmp = Path(tempfile.gettempdir()).resolve()
        with tempfile.TemporaryDirectory(dir=ROOT.parent if tmp.is_relative_to(ROOT) else tmp) as work:
            bin_dir = Path(work) / "bin"
            bin_dir.mkdir()
            for name in ("bash", "dirname", "python3"):
                (bin_dir / name).symlink_to(sys.executable if name == "python3" else shutil.which(name))
            env = {"PATH": str(bin_dir), "PYTHONDONTWRITEBYTECODE": "1"}
            cases = inventory()
            for machine in (None, "ZF155", "NF130"):
                with self.subTest(machine=machine):
                    dest = Path(work) / (machine or "library")
                    script = [f"{machine}/scripts/export.sh"] if machine else ["OpenTuring/export.sh", "--library"]
                    subprocess.run(["bash", *script, dest], cwd=ROOT, check=True)
                    for name in (".git", ".lake", ".github/ci/publication.py",
                                 ".github/ci/tests/test_inventory_diff.py", ".github/ci/tests/test_zf_preflight.py",
                                 ".github/ci/tests/test_portable_suite_export.py"):
                        self.assertFalse((dest / name).exists(), name)
                    self.assertTrue((dest / ".github/audit/check_comparator_audit.py").is_file())
                    landing_page = (dest / "README.md").read_text()
                    for target in ("OpenTuring/README.md", ".github/ci/external/README.md",
                                   "LICENSE", "Vendor/README.md"):
                        self.assertTrue((dest / target).is_file())
                        self.assertIn(f"]({target}", landing_page)
                    command = [sys.executable, ".github/ci/check_suite.py"]
                    listing = subprocess.check_output([*command, "list", "--json"], cwd=dest, env=env)
                    actual = json.loads(listing)["cases"]
                    expected = {case["id"] for case in cases if case["mode"] not in {"ci", "git"}
                                and (case["mode"] not in {"source", "machine"} or case["name"] == machine)}
                    self.assertEqual({case["id"] for case in actual}, expected)
                    for case in actual:
                        self.assertTrue((dest / case["path"]).is_file(), case["id"])
                    # The import guard helper is loaded lazily, only when constructing commands.
                    explanation = subprocess.check_output([*command, "explain", "fixture:Logic/ExpandedNames.lean",
                                                           "--json"], cwd=dest, env=env)
                    commands = json.loads(explanation)["cases"][0]["commands"]
                    self.assertTrue(any(".github/ci/check_forbidden_imports.py" in cmd for cmd in commands))
                    selected = f"source:{machine}" if machine else "tool:foundation"
                    report = dest / "report.json"
                    result = subprocess.run([*command, "run", selected, "--report", report], cwd=dest,
                                            env=env, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    rows = json.loads(report.read_text())["cases"]
                    self.assertEqual([(row["id"], row["status"]) for row in rows], [(selected, "pass")])
