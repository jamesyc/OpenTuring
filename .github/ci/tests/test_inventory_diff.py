"""Retirement reporting observes Git data; only live routing chooses jobs."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import publication as ci
from check_forbidden_imports import GUARDED


class InventoryDiff(unittest.TestCase):
    def test_rename_and_consumer_removal_in_git_history(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ci, "ROOT", Path(tmp)):
            root = ci.ROOT
            (root / ci.TESTS).mkdir(parents=True)
            (root / ci.CI).mkdir()
            (root / ci.BENCHMARKS).mkdir()
            (root / ci.EXTERNAL).mkdir()
            for fixture in ("Retired.lean", "Kept.lean"):
                (root / ci.EXTERNAL / fixture).touch()
            (root / ci.CI / "check_external.py").touch()
            (root / ci.BENCHMARKS / "Former.lean").touch()
            (root / ci.TESTS / "Old.lean").touch()
            (root / ci.CI / "publication.py").touch()
            # Historical Python must never execute.
            (root / ci.CI / "check_consumers.py").write_text(
                'raise RuntimeError()\nCASES = {"minimal": [("past", "Old.lean")]}')
            (root / ci.CI / "test_catalog.py").write_text(
                'GIT_CASES = ("past",)\nTOOLS = AUDITS = CI_ONLY = {}\n'
                'EXTERNAL = {"future-consumer": ".github/ci/check_external.py"}\n'
                'MEASUREMENTS = {"Former.lean": [("run", "2")]}')

            def commit():
                ci.git("add", ".")
                ci.git("-c", "user.email=test@invalid", "-c", "user.name=Test", "commit", "-qm", "fixture")

            ci.git("init", "-q")
            commit()
            base = ci.git("rev-parse", "HEAD").decode().strip()
            (root / ci.BENCHMARKS / "Former.lean").unlink()
            (root / ci.EXTERNAL / "Retired.lean").unlink()
            (root / ci.TESTS / "Old.lean").rename(root / ci.TESTS / "New.lean")
            (root / ci.CI / "check_consumers.py").write_text("CASES = {}")
            commit()
            summary = root / "summary"
            with patch.dict(os.environ, GITHUB_STEP_SUMMARY=str(summary)), patch.dict(ci.CASES, {g: [] for g in ci.PUBLIC_GROUPS}), \
                    redirect_stderr(StringIO()) as err, redirect_stdout(StringIO()) as output:
                ci.plan(base)
            self.assertIn("::warning::", err.getvalue())
            self.assertIn('["benchmark:Former.lean", "clean:past", "external-member:Retired.lean", "fixture:Old.lean", '
                          '"git:past", "measure:Former.lean:run:2"]', summary.read_text())
            self.assertIn("fixture:New.lean", summary.read_text())
            self.assertNotIn("external:future-consumer", summary.read_text())
            jobs = dict(line.split("=", 1) for line in output.getvalue().splitlines())
            self.assertEqual(json.loads(jobs["fixtures"]), [".github/tests/New.lean"])
            self.assertEqual(jobs["external"], "true")

    def test_unknown_inventory_broadens_instead_of_reporting_zero(self):
        with patch.object(ci, "historical_ids", side_effect=ValueError), \
                patch.object(ci, "git", return_value=b"README.md\0"), \
                patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0)), \
                patch.object(ci, "route", return_value={"consumers": []}) as route, \
                redirect_stderr(StringIO()) as err, redirect_stdout(StringIO()):
            ci.plan("a" * 40)
        self.assertIn("retired IDs unknown", err.getvalue())
        route.assert_called_once_with(None)

    def test_guard_wiring_and_inputs(self):
        workflow = (ci.ROOT / ".github/workflows/check.yml").read_text()
        self.assertIn('lake env python3 .github/ci/check_suite.py run --fixtures-json "$FIXTURES" --fail-fast',
                      workflow)
        for path in ("check_suite.py", "test_catalog.py"):
            selected = ci.route({ci.CI / path})
            self.assertLessEqual(set(GUARDED), set(selected["fixtures"]))
            self.assertIn(".github/benchmarks/FormulaSize.lean", selected["fixtures"])
        self.assertIn('needs: [package, public-library, audits, fixtures, consumers, external, machines]', workflow)
        for path in ("check_forbidden_imports.py", "library_graph.py", "tests/test_forbidden_imports.py"):
            with self.subTest(path=path):
                selected = ci.route({ci.CI / path})
                self.assertLessEqual(set(GUARDED), set(selected["fixtures"]))
        self.assertEqual(ci.route({Path(GUARDED[0])})["fixtures"], [GUARDED[0]])

    def test_historical_core_registration_needs_dispatcher(self):
        files = {"NF130/scripts/check-partial.sh", "NF130/formalization/lakefile.toml",
                 ".github/ci/check_consumers.py", ".github/ci/test_catalog.py"}

        def read(command, *args):
            if command == "ls-tree":
                return "\0".join(sorted(files)).encode()
            if args[0].endswith("check_consumers.py"):
                return b"CASES = {}"
            return b"GIT_CASES = ()\nTOOLS = {}\nAUDITS = {}\nCI_ONLY = {}\nMEASUREMENTS = {}"

        ids = {"machine:NF130", "source:NF130"}
        with patch.object(ci, "git", side_effect=read):
            self.assertTrue(ids.isdisjoint(ci.historical_ids("a" * 40)))
            files.add("NF130/scripts/check.sh")
            self.assertTrue(ids <= ci.historical_ids("b" * 40))

    def test_legacy_git_selector_is_read_not_guessed(self):
        self.assertEqual(ci.legacy_git_cases(
            'def consumer_shards(cases):\n return [name for name in cases if name in ("old",)]'), ("old",))
        with self.assertRaises(ValueError):
            ci.legacy_git_cases("def consumer_shards(cases): return []")
