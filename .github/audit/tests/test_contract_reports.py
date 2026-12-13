"""Exercise baseline parsing/reporting without invoking Lean or the network."""
import contextlib
import copy
import io
import json
import os
from pathlib import Path
import tempfile
import subprocess
import unittest
from unittest import mock
import zipfile

from contract_report import FORMAT, parse_report, validate_report
import contract_baseline as fetcher
import module_contracts as driver

ROOT = driver.ROOT


def report():
    return {
        "format": FORMAT,
        "coverage": "complete",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "modules": {"OpenTuring.Example": {
            "imports": [], "declarations": {}, "aliases": [], "instances": [],
            "simp_sets": [], "reducibility": [], "reducibility_overrides": [], "syntax": [],
        }},
    }


class ContractReportTests(unittest.TestCase):
    def test_readable_types_are_only_for_display(self):
        before = report()
        declaration = dict(kind="definition", unsafe=False, partial=False, exposed_body=True,
                           universes=[], axioms=[], private_type_dependencies=[],
                           type_sha256="0" * 64, exposed_definition_sha256=None,
                           type_text="Nat → Nat")
        before["modules"]["OpenTuring.Example"]["declarations"]["OpenTuring.example"] = declaration
        after = copy.deepcopy(before)
        after["modules"]["OpenTuring.Example"]["declarations"]["OpenTuring.example"].update(
            type_sha256="1" * 64, type_text="Bool → Nat")
        diff = driver.compare(before, after)
        detail = diff["modules"]["OpenTuring.Example"]["readable_changes"]["OpenTuring.example"]
        self.assertEqual(detail["before"], "Nat → Nat")
        self.assertEqual(detail["after"], "Bool → Nat")
        self.assertIn("Nat → Nat", driver.summary(diff))
        self.assertIn("Bool → Nat", driver.summary(diff))
        self.assertIn("OpenTuring.example", driver.catalog(after))
        self.assertEqual(detail["fields"], ["type_sha256"])

        current = copy.deepcopy(before)
        declaration["type_text"] = "Nat →\n  Nat"
        self.assertEqual(driver.compare(before, current)["modules"], {})
        del declaration["type_text"]
        self.assertEqual(before["format"], 4)
        self.assertEqual(driver.compare(before, current)["modules"], {})
        declaration["axioms"] = ["Classical.choice"]
        change = driver.compare(before, current)["modules"]["OpenTuring.Example"]
        self.assertEqual(change["changed_declarations"], {"OpenTuring.example": ["axioms"]})
        self.assertIsNone(change["readable_changes"]["OpenTuring.example"]["before"])
        self.assertEqual(driver.compare(current, report())["modules"]["OpenTuring.Example"]["removed_declarations"],
                         ["OpenTuring.example"])
        self.assertTrue(driver.compare(current, dict(current, lean_toolchain="other"))["toolchain_changed"])

    def test_catalog_is_opt_in(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory), \
                mock.patch.object(driver, "modules", return_value={"OpenTuring.Example"}), \
                mock.patch.object(driver, "audit", return_value=report()), \
                contextlib.redirect_stdout(io.StringIO()):
            existing = Path(".lake/reports/component-contracts.md")
            existing.parent.mkdir(parents=True)
            existing.write_text("preserve this report")
            self.assertEqual(driver.main([]), 0)
            self.assertEqual(existing.read_text(), "preserve this report")
            self.assertEqual(driver.main(["--catalog", "custom/catalog.md"]), 0)
            self.assertEqual(Path("custom/catalog.md").read_text(), driver.catalog(report()))

    def test_invalid_shapes(self):
        malformed = [7, [], {}, {"format": True}, {"format": 0}, {"format": "3"},
                     {"format": FORMAT, "lean_toolchain": "test", "modules": []}]
        for value in malformed:
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    parse_report(json.dumps(value))
                self.assertEqual(driver.compare(value, report())["status"], "invalid_baseline")

    def test_known_schema(self):
        current = report()
        self.assertEqual(parse_report(json.dumps(current)), current)
        declaration = {
            "kind": "definition", "unsafe": False, "partial": False, "exposed_body": True,
            "universes": [], "axioms": [], "private_type_dependencies": [],
            "type_sha256": "0" * 64, "exposed_definition_sha256": "1" * 64,
            "type_text": "Nat → Nat",
        }
        current["modules"]["OpenTuring.Example"]["declarations"]["OpenTuring.example"] = declaration
        validate_report(current)
        for field, value in [("kind", []), ("unsafe", 0), ("universes", {}),
                             ("type_sha256", "invalid"), ("type_text", 42), ("exposed_definition_sha256", [])]:
            with self.subTest(field=field):
                malformed = copy.deepcopy(current)
                malformed["modules"]["OpenTuring.Example"]["declarations"]["OpenTuring.example"][field] = value
                with self.assertRaises(ValueError):
                    validate_report(malformed)
        for field in ("declarations", "instances"):
            with self.subTest(module_field=field):
                malformed = report()
                malformed["modules"]["OpenTuring.Example"][field] = None
                with self.assertRaises(ValueError):
                    validate_report(malformed)

    def test_empty_audit_fails_before_lean_is_run(self):
        with mock.patch.object(driver, "modules", return_value={}), \
                mock.patch.object(driver, "audit") as audit, contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit):
                driver.main([])
            audit.assert_not_called()

    def test_complete_audit_requires_declarations_but_allows_empty_facades(self):
        empty = dict(report()["modules"]["OpenTuring.Example"],
                     module="OpenTuring.Facade", declarations=[])
        exported = dict(empty, module="OpenTuring.Example", declarations=[{
            "name": "OpenTuring.example", "kind": "theorem", "unsafe": False,
            "partial": False, "exposed_body": False, "universes": [],
            "type": [["const", "True", []]], "type_text": "True",
            "exposed_definition": None, "axioms": [], "private_type_dependencies": [],
        }])
        with mock.patch.object(driver.subprocess, "run") as run, \
                contextlib.redirect_stdout(io.StringIO()):
            run.return_value = mock.Mock(stdout=json.dumps(empty) + "\n")
            with self.assertRaisesRegex(RuntimeError, "no public declarations"):
                driver.audit(["OpenTuring.Facade"], 24, 3072, coverage="complete")
            selected = driver.audit(["OpenTuring.Facade"], 24, 3072)
            self.assertEqual(selected["modules"]["OpenTuring.Facade"]["declarations"], {})
            run.return_value = mock.Mock(stdout="\n".join(map(json.dumps, [empty, exported])) + "\n")
            complete = driver.audit(["OpenTuring.Facade", "OpenTuring.Example"],
                                    24, 3072, coverage="complete")
            validate_report(complete)
            self.assertEqual(complete["modules"]["OpenTuring.Facade"]["declarations"], {})
            self.assertIn("OpenTuring.example", complete["modules"]["OpenTuring.Example"]["declarations"])

    def test_empty_inventory_and_invalid_export_rows_are_rejected(self):
        empty = report()
        empty["modules"] = {}
        with self.assertRaises(ValueError):
            validate_report(empty)
        for field in ("imports", "aliases", "instances", "simp_sets", "reducibility",
                      "reducibility_overrides", "syntax"):
            with self.subTest(field=field):
                malformed = report()
                malformed["modules"]["OpenTuring.Example"][field] = [None]
                self.assertEqual(driver.compare(malformed, malformed)["status"], "invalid_baseline")

    def test_nested_exports(self):
        def scoped(value):
            return {"scope": None, "value": value}

        current = report()
        module = current["modules"]["OpenTuring.Example"]
        module.update(
            imports=[dict(module="Std", importAll=False, isExported=True, isMeta=False)],
            aliases=[dict(name="short", target="full")],
            instances=[scoped(dict(name=None, priority=1, argument_order=[0], attribute_kind="global"))],
            simp_sets=[dict(attribute="simp", entries=[scoped(dict(kind="equations", name="f", equations=["eq"]))])],
            reducibility=[dict(name="f", status="[reducible]")],
            reducibility_overrides=[scoped(dict(name="f", status="[irreducible]"))],
            syntax=[scoped(dict(kind="token", token="!"))],
        )
        validate_report(current)
        for row, key, bad in [
            (module["imports"][0], "isMeta", 1),
            (module["aliases"][0], "target", None),
            (module["instances"][0]["value"], "argument_order", [False]),
            (module["instances"][0]["value"], "priority", -1),
            (module["simp_sets"][0]["entries"][0]["value"], "equations", [1]),
            (module["reducibility"][0], "status", {}),
            (module["reducibility_overrides"][0], "scope", 0),
            (module["syntax"][0]["value"], "kind", "unknown"),
        ]:
            with self.subTest(key=key), mock.patch.dict(row, {key: bad}):
                self.assertEqual(driver.compare(current, report())["status"], "invalid_baseline")

    def test_only_missing_artifacts_try_documentation_parent(self):
        base, older = "a" * 40, "b" * 40
        available = (b"report", {"status": "available", "base_commit": older})
        with mock.patch.object(fetcher, "fetch", return_value=available) as fetch, \
                mock.patch.object(fetcher, "before_documentation", return_value=older) as parent:
            fetcher.fetch_baseline("owner/repo", base, "token")
            parent.assert_not_called()
            fetch.side_effect = [(None, {"status": "no_successful_base_artifact"}), available]
            content, status = fetcher.fetch_baseline("owner/repo", base, "token")
            self.assertEqual(content, b"report")
            self.assertEqual(status["artifact_commit"], older)
            self.assertEqual(status["base_commit"], base)
            self.assertIn(older, fetcher.describe(status))
            fetch.assert_called_with("owner/repo", older, "token")
        self.assertIn("HTTP 403", fetcher.describe({"status": "artifact_api_unavailable", "http_status": 403}))

    def test_baseline_requires_unchanged_non_documentation_files(self):
        base, older = "a" * 40, "b" * 40
        for code in (0, 1, 128):
            with self.subTest(code=code), mock.patch.object(fetcher.subprocess, "run", side_effect=[
                mock.Mock(returncode=0, stdout=older), mock.Mock(returncode=code),
            ]):
                self.assertEqual(fetcher.before_documentation(base), older if code == 0 else None)

    def test_unknown_formats_are_incomparable(self):
        # Neither an older nor a newer format must provide the current fields.
        for version in (FORMAT - 1, FORMAT + 1):
            with self.subTest(version=version):
                previous = parse_report(json.dumps({"format": version}))
                self.assertEqual(driver.compare(previous, report()), {
                    "status": "incomparable_format", "previous_format": version,
                    "current_format": FORMAT,
                })

    def test_selected_coverage_does_not_claim_unobserved_changes(self):
        complete = report()
        complete["modules"]["OpenTuring.Other"] = copy.deepcopy(complete["modules"]["OpenTuring.Example"])
        selected = report()
        selected["coverage"] = "selected"
        difference = driver.compare(complete, selected)
        self.assertEqual(difference["modules"], {})
        self.assertEqual(difference["compared_module_count"], 1)
        self.assertEqual(difference["excluded_baseline_modules"], ["OpenTuring.Other"])
        self.assertEqual(difference["unbaselined_current_modules"], [])
        difference = driver.compare(selected, complete)
        self.assertEqual(difference["modules"], {})
        self.assertEqual(difference["unbaselined_current_modules"], ["OpenTuring.Other"])
        self.assertEqual(difference["excluded_baseline_modules"], [])
        # Complete reports still establish genuine additions and removals.
        self.assertEqual(driver.compare(complete, report())["modules"], {
            "OpenTuring.Other": {"status": "removed"}})
        self.assertEqual(driver.compare(report(), complete)["modules"], {
            "OpenTuring.Other": {"status": "added"}})
        self.assertEqual(driver.compare(selected, selected)["modules"], {})

    def test_strict_selected_baseline_reports_missing_coverage(self):
        with tempfile.TemporaryDirectory(prefix="contract-coverage-") as directory:
            work = Path(directory)
            selected = report()
            selected["coverage"] = "selected"
            selected["modules"]["OpenTuring.Other"] = selected["modules"].pop("OpenTuring.Example")
            baseline = work / "baseline.json"
            baseline.write_text(json.dumps(selected))
            args = ["--baseline", str(baseline), "--output", str(work / "current.json"),
                    "--diff-output", str(work / "diff.json"), "--summary", str(work / "diff.md")]
            with mock.patch.object(driver, "modules", return_value={"OpenTuring.Example"}), \
                    mock.patch.object(driver, "audit", return_value=report()), \
                    contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(SystemExit):
                    driver.main(args)
                self.assertEqual(driver.main(args + ["--report-only-diff"]), 0)
                difference = json.loads((work / "diff.json").read_text())
                self.assertEqual(difference["unbaselined_current_modules"], ["OpenTuring.Example"])
                self.assertEqual(difference["modules"], {"OpenTuring.Other": {"status": "removed"}})

    def test_missing_artifact_fallback_checks_out_the_exact_base(self):
        with tempfile.TemporaryDirectory(prefix="exact-contract-base-") as directory:
            root = Path(directory)
            work = root / "repository"
            work.mkdir()
            git = ["git", "-C", str(work)]
            subprocess.run([*git, "init", "-q"], check=True)
            checks = work / ".github/checks"
            checks.mkdir(parents=True)
            (checks.parent / "ci.py").write_text("assert open('snapshot').read() == 'base'\n")
            (checks / "module-contracts.py").write_text(
                "from pathlib import Path\n"
                "assert Path('snapshot').read_text() == 'base'\n"
                "report = Path('.lake/reports/public-contracts.json')\n"
                "report.parent.mkdir(parents=True)\n"
                f"report.write_text({json.dumps(report())!r})\n")
            (work / "snapshot").write_text("base")
            subprocess.run([*git, "add", "."], check=True)
            tree = subprocess.check_output([*git, "write-tree"], text=True).strip()
            base = subprocess.check_output(
                [*git, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                 "commit-tree", tree, "-m", "Baseline fixture"], text=True).strip()
            (work / "snapshot").write_text("current")
            lake = root / "lake"
            lake.write_text("#!/bin/sh\n"
                            "if [ \"$1\" = build ]; then test \"$#\" = 1 && test \"$(cat snapshot)\" = base; "
                            "else shift; exec \"$@\"; fi\n")
            lake.chmod(0o755)
            with mock.patch.dict(os.environ, PATH=str(root) + os.pathsep + os.environ["PATH"]):
                baseline = fetcher.recompute(base, work)
            self.assertEqual(parse_report(baseline), report())
            self.assertEqual((work / "snapshot").read_text(), "current")

    def test_fetch_validates_selected_json_member(self):
        base = "a" * 40
        for content, accepted in [(b"7", False), (b"[]", False), (b"{}", False),
                                  (json.dumps(report()).encode(), True),
                                  (json.dumps({"format": FORMAT + 1}).encode(), True)]:
            with self.subTest(content=content):
                archive = io.BytesIO()
                with zipfile.ZipFile(archive, "w") as bundle:
                    bundle.writestr("public-contracts.json", content)
                    bundle.writestr("../not-extracted", b"ignored")
                runs = io.BytesIO(json.dumps({"workflow_runs": [{"head_sha": base, "id": 1}]}).encode())
                artifacts = io.BytesIO(json.dumps({"artifacts": [
                    {"name": "public-contracts", "expired": False, "id": 2},
                ]}).encode())
                opener = mock.Mock()
                opener.open.return_value = io.BytesIO(archive.getvalue())
                with mock.patch.object(fetcher.urllib.request, "urlopen", side_effect=[runs, artifacts]), \
                        mock.patch.object(fetcher.urllib.request, "build_opener", return_value=opener):
                    if accepted:
                        result, status = fetcher.fetch("owner/repository", base, "token")
                        self.assertEqual(result, content)
                        self.assertEqual(status["status"], "available")
                    else:
                        with self.assertRaises(ValueError):
                            fetcher.fetch("owner/repository", base, "token")

    def test_optional_reporting_and_strict_rejection(self):
        (ROOT / ".lake").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="contract-report-", dir=ROOT / ".lake") as directory:
            work = Path(directory)
            baseline = work / "baseline.json"
            output, difference, summary = (work / name for name in ("current.json", "diff.json", "diff.md"))
            args = ["--baseline-if-available", str(baseline), "--output", str(output),
                    "--diff-output", str(difference), "--summary", str(summary)]
            with mock.patch.object(driver, "modules", return_value={"OpenTuring.Example"}), \
                    mock.patch.object(driver, "audit", return_value=report()), \
                    contextlib.redirect_stdout(io.StringIO()):
                for content in (b"7", b"[]", b"{}", b"not JSON", b"\xff"):
                    with self.subTest(content=content):
                        baseline.write_bytes(content)
                        self.assertEqual(driver.main(args + ["--report-only-diff"]), 0)
                        self.assertEqual(json.loads(difference.read_text())["status"], "invalid_baseline")
                        self.assertIn("invalid baseline", summary.read_text())
                        self.assertEqual(json.loads(output.read_text()), report())
                        with self.assertRaises(SystemExit):
                            driver.main(args)
                baseline.write_text(json.dumps({"format": FORMAT + 1}))
                self.assertEqual(driver.main(args + ["--report-only-diff"]), 0)
                self.assertEqual(json.loads(difference.read_text())["status"], "incomparable_format")
                with self.assertRaises(SystemExit):
                    driver.main(args)


if __name__ == "__main__":
    unittest.main()
