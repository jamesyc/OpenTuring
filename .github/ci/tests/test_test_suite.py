"""Exercise discovery and dispatch without building packages or requiring Git."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check_suite as suite
import test_catalog as catalog
from check_consumers import CASES
from check_forbidden_imports import GUARDED


def sample(portable=False):
    return catalog.catalog_rows(
        {"API/Run.lean": ["OpenTuring.API"], "Misc.lean": [], "Host.lean": []},
        {"FormulaSize.lean": [], "CompactHistory.lean": [], "Replay.lean": []},
        {"minimal": [("run", "API/Run.lean")], "host": [("providers", "Host.lean")]},
        {"Example": Path("Example/formalization")}, portable=portable)


class Inventory(unittest.TestCase):
    def test_current_tree_including_export(self):
        with patch.object(subprocess, "run", side_effect=AssertionError("external tool called")):
            rows = catalog.inventory()
        by_id = {row["id"]: row for row in rows}
        self.assertEqual(list(by_id), sorted(by_id))
        self.assertEqual(len(by_id), len(rows))
        for row in rows:
            self.assertTrue((catalog.ROOT / row["path"]).is_file(), row)
            self.assertEqual(row["id"], f"{row['mode']}:{row['name']}")
        for mode, folder in [("fixture", "tests"), ("benchmark", "benchmarks")]:
            expected = {p.relative_to(catalog.ROOT).as_posix()
                        for p in (catalog.ROOT / ".github" / folder).rglob("*.lean")}
            self.assertEqual(expected, {r["path"] for r in rows if r["mode"] == mode})
        for group, cases in CASES.items():
            mode = "host" if group == "host" else "clean"
            for name, fixture in cases:
                row = by_id[f"{mode}:{name}"]
                self.assertEqual(row["path"], f".github/tests/{fixture}")
                self.assertEqual(row["group"], group)
        is_full = (catalog.ROOT / ".github/ci/publication.py").is_file()
        self.assertCountEqual([r["name"] for r in rows if r["mode"] == "git"],
                              catalog.GIT_CASES if is_full else [])
        self.assertEqual(is_full, any(r["mode"] == "ci" for r in rows))
        machines = {p.parent.parent.name for p in catalog.ROOT.glob("*/scripts/check.sh")}
        for mode in ("source", "machine"):
            self.assertEqual(machines, {r["name"] for r in rows if r["mode"] == mode})

    def test_historical_data_no_checkout(self):
        rows = sample()
        ids = {r["id"] for r in rows}
        self.assertTrue({"clean:run", "fixture:API/Run.lean", "git:run", "host:providers"} <= ids)
        self.assertEqual({r["id"] for r in sample(portable=True)},
                         {r["id"] for r in rows if r["mode"] not in {"git", "ci"}})
        self.assertNotIn("git:run", [r["id"] for r in catalog.catalog_rows(
            {"X.lean": []}, {}, {"minimal": [("run", "X.lean")]}, {}, git_cases=())])

    def test_no_duplicate_or_dangling_cases(self):
        for consumers in ({"library": [("missing", "Gone.lean")]},
                          {"minimal": [("x", "X.lean")], "host": [("x", "X.lean")]},
                          {"host": [("run", "X.lean")]}):
            with self.subTest(consumers=consumers), self.assertRaises(ValueError):
                catalog.catalog_rows({"X.lean": []}, {}, consumers, {})
        for path in ("../X.lean", "/X.lean", "X/../Y.lean", "X\\Y.lean", "X:arg.lean"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                catalog.catalog_rows({path: []}, {}, {}, {})


class Dispatch(unittest.TestCase):
    def invoke(self, *args, outcomes=(), rows=None):
        stdout, stderr = StringIO(), StringIO()
        with (patch.object(suite, "inventory", return_value=sample() if rows is None else rows),
              patch.object(subprocess, "run", side_effect=outcomes) as run,
              redirect_stdout(stdout), redirect_stderr(stderr)):
            try:
                code = suite.main([*args, "--json"])
            except SystemExit as exc:
                code = exc.code
        return code, (json.loads(stdout.getvalue()) if stdout.getvalue() else stderr.getvalue()), [
            call.args[0] for call in run.call_args_list]

    def test_read_only_commands_and_qualified_selection(self):
        code, report, calls = self.invoke("list", "--mode", "fixture")
        self.assertEqual((code, calls, report["summary"]), (0, [], {"selected": 3}))
        code, report, calls = self.invoke("explain", "--mode", "clean", "--case", "run")
        self.assertEqual((code, calls), (0, []))
        row, = report["cases"]
        self.assertEqual(row["id"], "clean:run")
        self.assertIn("mode=clean", row["reason"])
        self.assertEqual(row["imports"], ["OpenTuring.API"])
        self.assertEqual(row["commands"][0][-4:], ["--group", "minimal", "--case", "run"])

    def test_invalid_or_ambiguous_run_never_broadens(self):
        for args in ((), ("missing",), ("--case", "run"), ("--group", "minimal"),
                     ("--mode", "clean", "--case", "run", "--case", "missing"),
                     ("host:providers", "--git-ref", "a" * 40), ("git:run",),
                     ("git:run", "--git-ref", "HEAD"), ("clean:run", "--git-url", "example")):
            with self.subTest(args=args):
                code, _, calls = self.invoke("run", *args)
                self.assertEqual((code, calls), (2, []))

    def test_one_external_package_including_exports(self):
        code, report, calls = self.invoke("run", "external:future-consumer", "--dependency-cache", ".",
            rows=sample(portable=True), outcomes=[subprocess.CompletedProcess([], 0)])
        self.assertEqual((code, report["summary"]["pass"]), (0, 1))
        self.assertEqual(calls, [["python3", ".github/ci/check_external.py",
                                  "--dependency-cache", str(Path.cwd())]])

    def test_consumer_isolation(self):
        ids = ["git:run", "clean:run", "host:providers"]
        code, report, calls = self.invoke("run", *ids, "--git-ref", "a" * 40,
            "--git-url", "https://example.org/project.git",
            outcomes=[subprocess.CompletedProcess([], 0)] * 3)
        self.assertEqual(code, 0)
        self.assertCountEqual([r["id"] for r in report["cases"]], ids)
        for row, command in zip(report["cases"], calls):
            self.assertEqual(command[2:6], ["--group", row["group"], "--case", row["name"]])
            self.assertEqual("--git-ref" in command, row["mode"] == "git")
            self.assertEqual("--git-url" in command, row["mode"] == "git")

    def test_fixture_support_once_and_failure_isolation(self):
        sources = {"A.lean": ["OTAxiomCheck"], "B.lean": ["OTAxiomCheck"], "C.lean": []}
        for failure in (0, 1):
            rows = catalog.catalog_rows(sources, {}, {}, {}, git_cases=())
            outcomes = [subprocess.CompletedProcess([], n) for n in (failure, 0, 0, 0)]
            code, report, calls = self.invoke("run", "--mode", "fixture", rows=rows, outcomes=outcomes)
            self.assertEqual((code, calls.count(["lake", "build", "OTAxiomCheck"])), (failure, 1))
            self.assertEqual([r["status"] for r in report["cases"]],
                             ["fail", "skipped", "pass"] if failure else ["pass"] * 3)

    def test_separate_lean_processes_and_measurement_arguments(self):
        code, report, calls = self.invoke("run", "--mode", "fixture", "--mode", "benchmark",
            "--mode", "measure", outcomes=[subprocess.CompletedProcess([], 0)] * 11)
        self.assertEqual((code, len(calls)), (0, 11))
        for row, command in zip(report["cases"], calls):
            self.assertEqual(command[:3], ["lake", "env", "lean"])
            if row["mode"] == "measure":
                self.assertEqual(command[-4:], ["--run", row["path"], *row["args"]])
            else:
                self.assertEqual(command[3:], [row["path"]])

    def test_publication_plan_preserves_exact_order_and_one_guard_batch(self):
        benchmarks = {".github/benchmarks/FormulaSize.lean": [], ".github/benchmarks/CompactHistory.lean": []}
        fixtures = [*GUARDED[:2], ".github/tests/Ordinary.lean"]
        rows = catalog.catalog_rows(
            {p.removeprefix(".github/tests/"): [] for p in fixtures},
            {p.removeprefix(".github/benchmarks/"): [] for p in benchmarks},
            {"minimal": [("nf", "Ordinary.lean")]}, {})
        planned = [list(benchmarks)[0], fixtures[1], fixtures[2], fixtures[0], list(benchmarks)[1]]
        code, report, calls = self.invoke("run", "--fixtures-json", json.dumps(planned), "--fail-fast",
            rows=rows, outcomes=[subprocess.CompletedProcess([], 0)] * (len(planned) + 1))
        self.assertEqual((code, calls[:-1]), (0, [["lean", path] for path in planned]))
        self.assertEqual(calls[-1][:-1],
                         ["python3", ".github/ci/check_forbidden_imports.py", "--mutant-only", "--fixtures-json"])
        self.assertEqual(json.loads(calls[-1][-1]), [fixtures[1], fixtures[0]])
        self.assertEqual([r["path"] for r in report["cases"]], planned)
        self.assertEqual([r["mode"] for r in report["cases"]],
                         ["benchmark", "fixture", "fixture", "fixture", "benchmark"])
        self.assertEqual(report["summary"]["pass"], len(planned))

    def test_publication_plan_fails_closed(self):
        good = ".github/tests/API/Run.lean"
        for value in ("", "null", "[", "[]", "{}", "[2]", '[""]',
                      json.dumps([good, good]), json.dumps([good, ".github/tests/Unknown.lean"]),
                      json.dumps([good, "measure:formula-size"])):
            with self.subTest(value=value):
                code, _, calls = self.invoke("run", "--fixtures-json", value)
                self.assertEqual((code, calls), (2, []))
        for action, selectors in (("list", []), ("explain", []), ("run", ["--mode", "fixture"]),
                                  ("run", ["--case", "run"]), ("run", ["fixture:API/Run.lean"])):
            with self.subTest(action=action, selectors=selectors):
                code, _, calls = self.invoke(action, "--fixtures-json", json.dumps([good]), *selectors)
                self.assertEqual((code, calls), (2, []))

    def test_publication_plan_compile_and_guard_failures_fail_gate(self):
        guarded = GUARDED[0]
        ordinary = ".github/tests/Ordinary.lean"
        rows = catalog.catalog_rows(
            {p.removeprefix(".github/tests/"): [] for p in [guarded, ordinary]}, {}, {}, {})
        for sequence in ([0, 1], [0, 0, 1]):
            with self.subTest(sequence=sequence):
                code, report, calls = self.invoke("run", "--fixtures-json", json.dumps([guarded, ordinary]),
                    "--fail-fast", rows=rows, outcomes=[subprocess.CompletedProcess([], n) for n in sequence])
                self.assertEqual((code, len(calls)), (1, len(sequence)))
                self.assertEqual(report["summary"]["fail"], 1)
                if len(sequence) == 2:
                    self.assertEqual(report["cases"][0]["status"], "skipped")
                    self.assertIn("Lean passed", report["cases"][0]["detail"])
                    self.assertEqual(calls[-1], ["lean", ordinary])
                else:
                    self.assertEqual(report["cases"][0]["failed_command"], calls[-1])
                    self.assertEqual(report["cases"][1]["status"], "pass")

    def test_guarded_fixture_fails_if_negative_control_fails(self):
        path = GUARDED[0]
        name = path.removeprefix(".github/tests/")
        rows = catalog.catalog_rows({name: []}, {}, {}, {})
        code, report, calls = self.invoke("run", "fixture:" + name, rows=rows,
            outcomes=[subprocess.CompletedProcess([], n) for n in [0, 1]])
        self.assertEqual((code, len(calls)), (1, 2))
        self.assertEqual(calls[1][-3:], ["--mutant-only", "--fixture", path])
        self.assertEqual(report["cases"][0]["failed_command"], calls[1])

    def test_failure_report_and_explicit_skips(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder) / "report.json"
            code, report, calls = self.invoke("run", "machine:Example", "source:Example",
                "tool:library", "--report", str(target), "--fail-fast",
                outcomes=[subprocess.CompletedProcess([], n) for n in [0, 7]])
            self.assertEqual(report, json.loads(target.read_text()))
        self.assertEqual(code, 1)
        self.assertEqual(calls, [["bash", "--", "Example/scripts/check.sh", "--full"],
                                 ["bash", "--", "Example/scripts/check.sh"]])
        self.assertEqual(report["summary"], {"selected": 3, "attempted": 2, "pass": 1,
                                             "fail": 1, "skipped": 1})
        self.assertEqual([r["returncode"] for r in report["cases"]], [0, 7, None])
        self.assertFalse(report["cases"][-1]["attempted"])

    def test_launch_error_and_ci_only_not_success(self):
        code, report, calls = self.invoke("run", "tool:library", "ci:public-library",
                                          outcomes=[FileNotFoundError("missing Python")])
        self.assertEqual((code, len(calls)), (1, 1))
        self.assertEqual([r["status"] for r in report["cases"]], ["skipped", "fail"])
        self.assertIn("missing Python", report["cases"][1]["detail"])
        code, report, calls = self.invoke("run", "ci:contract-baseline")
        self.assertEqual((code, calls, report["summary"]["skipped"]), (1, [], 1))
