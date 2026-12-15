"""Regression checks for export failure and consumer artifact validation."""
import json
import os
import shutil
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import check_consumers as consumers
import check_external as external
from check_library import check_document_links

ROOT = consumers.ROOT


class DistributionTests(unittest.TestCase):
    def setUp(self):
        temp_root = Path(tempfile.gettempdir()).resolve()
        if temp_root.is_relative_to(ROOT):
            temp_root = ROOT.parent
        workspace = tempfile.TemporaryDirectory(prefix="openturing-distribution-", dir=temp_root)
        self.addCleanup(workspace.cleanup)
        self.work = Path(workspace.name)

    def test_host_git_combination_fails_before_building(self):
        result = subprocess.run(["python3", str(ROOT / ".github/ci/check_consumers.py"),
                                 "--group", "host", "--git-ref", "a" * 40],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("local exported snapshot", result.stderr)

    def test_consumer_cache_links_only_matching_git_providers(self):
        cache = self.work / "cache"
        pinned = cache / "provider"
        pinned.mkdir(parents=True)
        subprocess.run(["git", "init", "-q"], cwd=pinned, check=True)
        tracked = pinned / "Source.lean"
        tracked.write_text("module\n")
        subprocess.run(["git", "add", tracked.name], cwd=pinned, check=True)
        subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                        "commit", "-qm", "provider"], cwd=pinned, check=True)
        (pinned / ".lake").mkdir()
        (pinned / ".lake/reusable.olean").touch()
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=pinned, text=True).strip()
        (cache / "Local").mkdir()
        (self.work / "lake-manifest.json").write_text(json.dumps({"packages": [
            {"name": "provider", "type": "git", "rev": revision},
            {"name": "Local", "type": "path"},
            {"name": "uncached", "type": "git", "rev": revision},
        ]}))
        consumer = self.work / "consumer"
        consumers.link_pinned_git_cache(self.work, consumer, cache, os.environ.copy())
        packages = consumer / ".lake/packages"
        self.assertEqual(list(packages.iterdir()), [packages / "provider"])
        self.assertEqual((packages / "provider").readlink(), pinned.resolve())
        self.assertTrue((packages / "provider/.lake/reusable.olean").is_file())

        tracked.write_text("module\n-- modified source at the same HEAD\n")
        dirty = self.work / "dirty"
        with self.assertRaisesRegex(ValueError, "provider: cached Git provider has tracked changes"):
            consumers.link_pinned_git_cache(self.work, dirty, cache, os.environ.copy())
        self.assertFalse((dirty / ".lake/packages/provider").is_symlink())

    def test_consumer_rejects_wrong_cache_revision_before_build(self):
        cache = self.work / "cache"
        (cache / "provider").mkdir(parents=True)
        (self.work / "lean-toolchain").write_text("toolchain")
        (self.work / "lake-manifest.json").write_text(json.dumps({"packages": [
            {"name": "provider", "type": "git", "rev": "a" * 40},
        ]}))
        fixtures = self.work / ".github/tests"
        fixtures.mkdir(parents=True)
        (fixtures / "Fixture.lean").touch()
        with mock.patch.object(consumers, "ROOT", self.work), \
                mock.patch.object(consumers.subprocess, "check_output", return_value="b" * 40), \
                mock.patch.object(consumers, "measure_build") as build:
            with self.assertRaisesRegex(ValueError, "provider: cache revision"):
                consumers.check_group(self.work, [("minimal", "fresh", "Fixture.lean")],
                                      cache, "c" * 40, None)
            build.assert_not_called()

    def test_consumer_drops_ambient_lake_overrides(self):
        overrides = {name: "/unrelated" for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR")}
        with mock.patch.dict(os.environ, overrides), \
                mock.patch.object(consumers, "measure_build") as build, \
                mock.patch.object(consumers, "check_artifacts") as artifacts:
            consumers.check_group(self.work, [("minimal", "fresh", "Machine/PartialRun.lean")],
                                  None, "c" * 40, None)
            build.assert_called_once()
            artifacts.assert_called_once()
            consumers.check_group(self.work, [("minimal", "timed", "Machine/PartialRun.lean")],
                                  None, "c" * 40, None, warm=True)
        self.assertEqual(build.call_count, 3)
        self.assertEqual(artifacts.call_count, 2)
        self.assertTrue(build.call_args.args[2].endswith(" warm"))
        for call in build.call_args_list:
            self.assertTrue(overrides.keys().isdisjoint(call.args[1]))
            self.assertEqual(call.args[1]["MATHLIB_NO_CACHE_ON_UPDATE"], "1")

    def test_consumer_propagates_failure_cleaning_library(self):
        old_build = self.work / "library/.lake/build"
        old_build.mkdir(parents=True)
        with mock.patch.object(consumers.subprocess, "run"), \
                mock.patch.object(consumers.shutil, "rmtree", side_effect=PermissionError("not clean")) as clean, \
                mock.patch.object(consumers, "measure_build") as build:
            with self.assertRaisesRegex(PermissionError, "not clean"):
                consumers.check_group(self.work, [("minimal", "fresh", "Machine/PartialRun.lean")],
                                      None, None, None)
            clean.assert_called_once_with(old_build)
            build.assert_not_called()

    def test_external_rejects_missing_or_changed_exported_fixtures_before_lake(self):
        fixture_rel = Path(".github/ci/external")
        fixture_dir = self.work / fixture_rel
        fixture_dir.mkdir(parents=True)
        (fixture_dir / "Example.lean").write_bytes(b"module\n")
        for name, contents, error in (
            ("omitted", None, "missing.*Example[.]lean"),
            ("changed", b"module\n-- changed\n", "fixture bytes differ: Example[.]lean"),
            ("unexpected", b"module\n", "unexpected.*Extra[.]lean"),
        ):
            with self.subTest(name=name), mock.patch.object(external, "ROOT", self.work), \
                    mock.patch.object(external, "FIXTURES", fixture_dir), \
                    mock.patch.object(external.subprocess, "run") as run:
                work = self.work / name
                shipped = work / "library" / fixture_rel
                shipped.mkdir(parents=True)
                if contents is not None:
                    (shipped / "Example.lean").write_bytes(contents)
                if name == "unexpected":
                    (shipped / "Extra.lean").write_bytes(b"module\n")
                with self.assertRaisesRegex(RuntimeError, error):
                    external.build(work, None)
                run.assert_called_once()
                self.assertEqual(run.call_args.args[0][0], "bash")
                self.assertFalse((work / "consumer").exists())

    def test_external_requires_exact_nonempty_artifact_closure(self):
        fixture_dir = self.work / ".github/ci/external"
        fixture_dir.mkdir(parents=True)
        source = b"module\nimport OpenTuring.Valid\n"
        (fixture_dir / "Example.lean").write_bytes(source)
        for contents in ([], ["Wrong"], ["Valid", "Extra"], ["Valid"]):
            work = self.work / str(len(list(self.work.iterdir())))
            library = work / "library"
            shipped = library / fixture_dir.relative_to(self.work)
            shipped.mkdir(parents=True)
            (shipped / "Example.lean").write_bytes(source)
            (library / "lean-toolchain").touch()
            leaf = library / "OpenTuring"
            leaf.mkdir()
            (leaf / "Valid.lean").touch()
            build = library / ".lake/build/lib/lean/OpenTuring"

            def build_stub(argv, **kwargs):
                if argv[0] == "lake":
                    artifacts = work / "consumer/.lake/build/lib/lean/FutureConsumer"
                    artifacts.mkdir(parents=True)
                    (artifacts / "Example.olean").touch()
                    build.mkdir(parents=True)
                    for name in contents:
                        (build / f"{name}.olean").touch()

            with self.subTest(contents=contents), mock.patch.object(external, "ROOT", self.work), \
                    mock.patch.object(external, "FIXTURES", fixture_dir), \
                    mock.patch.object(external.subprocess, "run", side_effect=build_stub):
                if contents == ["Valid"]:
                    external.build(work, None)
                else:
                    with self.assertRaisesRegex(RuntimeError, "exact OpenTuring closure"):
                        external.build(work, None)

    def test_library_export_is_self_contained(self):
        export = self.work / "library"
        subprocess.run(["bash", str(ROOT / "OpenTuring/export.sh"), "--library", str(export)],
                       capture_output=True, text=True, check=True)
        self.assertGreater(check_document_links(export), 0)
        self.assertTrue((export / "Vendor/Foundation").is_dir())
        self.assertEqual((export / ".gitattributes").read_bytes(), (ROOT / ".gitattributes").read_bytes())
        fixture = export / ".github/ci/external/WeakArithmetic.lean"
        source = fixture.read_bytes()
        fixture.unlink()
        with self.assertRaisesRegex(ValueError, "external/README[.]md: WeakArithmetic[.]lean"):
            check_document_links(export)
        fixture.write_bytes(source)
        (export / "OpenTuring/README.md").write_text("[missing](missing.lean)")
        with self.assertRaisesRegex(ValueError, "missing.lean"):
            check_document_links(export)

    def test_autocrlf_checkout_preserves_literal_and_indexed_inputs(self):
        # Use a fresh index: this should work even when ROOT is an unpacked ZIP.
        repo, checkout = self.work / "repo", self.work / "checkout"
        repo.mkdir()
        checkout.mkdir()
        paths = [".gitattributes", "ZF186/data/zf186.tm",
                 "OpenTuring/export.sh", "Vendor/FOUNDATION_LICENSE",
                 "Vendor/Foundation/FirstOrder/Arithmetic/Basic.lean"]
        for name in paths:
            (repo / name).parent.mkdir(parents=True, exist_ok=True)
            (repo / name).write_bytes((ROOT / name).read_bytes())
        for args in (["init", "-q"], ["add", "-f", "."],
                     ["checkout-index", "--all", f"--prefix={checkout.as_posix()}/"]):
            subprocess.run(["git", "-c", "core.autocrlf=true", *args], cwd=repo, check=True)
        for name in paths:
            with self.subTest(name=name):
                self.assertEqual((checkout / name).read_bytes(), (ROOT / name).read_bytes())

    def test_postfix_controller_rejects_cyclic_forced_zero_routes(self):
        import sys

        with mock.patch.object(sys, "path", [str(ROOT / "OpenTuring/scripts"), *sys.path]):
            from postfix_machine.assembly import assemble
            from postfix_machine import controller

        # Startup scans the window unchanged then asks for an inserted decrement
        # of known-zero register 0. Its return asks for the same decrement again.
        table = {(127 - j, bit): (bit, "L", 126 - j if j < 39 else 17)
                 for j in range(40) for bit in (0, 1)}
        table[26, 1] = (1, "L", 17)
        original_address = controller.address
        calls = 0

        def bounded_address(cells):
            nonlocal calls
            calls += 1
            self.assertLessEqual(calls, 12, "cycle detection failed to stop the route")
            return original_address(cells)

        with mock.patch.object(controller, "address", bounded_address):
            with self.assertRaisesRegex(ValueError, "Cyclic forced-zero controller route"):
                controller.certify(table, assemble(["A"]).code, 130)

    def test_consumer_cannot_pass_with_missing_source_or_build_roots(self):
        directories = {}
        for package in ("Consumer", "OpenTuring"):
            root = self.work / package
            root.mkdir()
            build = root / "build"
            build.mkdir()
            directories[package] = (str(root), str(build))
        packages = json.dumps([[pkg, *paths] for pkg, paths in directories.items()])
        source = self.work / "Consumer/Consumer.lean"
        source.write_text("module\nimport OpenTuring.Calculus.CGB2.Codes\n")
        (self.work / "Consumer/build/Consumer.olean").touch()
        with mock.patch.object(consumers.subprocess, "check_output", side_effect=[packages, "b" * 40]):
            with self.assertRaisesRegex(RuntimeError, "expected Git revision"):
                consumers.check_artifacts(self.work, source, "minimal", "nf", {}, git_ref="a" * 40)
        with mock.patch.object(consumers.subprocess, "check_output", return_value=packages):
            with self.assertRaisesRegex(RuntimeError, "no OpenTuring source modules"):
                consumers.check_artifacts(self.work, source, "library", "CGB2", {})
            edges = {"OpenTuring.Valid": set()}
            for missing in ("OpenTuring", "OpenTuring.Absent"):
                with self.subTest(missing=missing):
                    source.write_text(f"module\nimport OpenTuring.Valid\nimport {missing}\n")
                    with self.assertRaisesRegex(ValueError, "missing OpenTuring sources:"):
                        consumers.check_artifacts(self.work, source, "library", "CGB2", {}, edges)
            build = self.work / "OpenTuring/build/OpenTuring"
            build.mkdir()
            (build / "Wrong.olean").touch()
            (build / "Valid.olean").mkdir()  # A directory is not an artifact.
            source.write_text("module\nimport OpenTuring.Valid\n")
            with self.assertRaisesRegex(RuntimeError, "unexpected .*Wrong.*missing .*Valid"):
                consumers.check_artifacts(self.work, source, "library", "CGB2", {}, edges)
            (build / "Wrong.olean").unlink()
            (build / "Valid.olean").rmdir()
            build.rmdir()
            (self.work / "OpenTuring/build").rmdir()
            with self.assertRaisesRegex(RuntimeError, "missing source or build root"):
                consumers.check_artifacts(self.work, source, "library", "CGB2", {})


if __name__ == "__main__":
    unittest.main()
