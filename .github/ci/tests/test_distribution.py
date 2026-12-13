"""Regression checks for export failure and consumer artifact validation."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

import check_consumers as consumers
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

    def test_library_export_is_self_contained(self):
        export = self.work / "library"
        subprocess.run(["bash", str(ROOT / "OpenTuring/export.sh"), "--library", str(export)],
                       capture_output=True, text=True, check=True)
        self.assertGreater(check_document_links(export), 0)
        self.assertTrue((export / "Vendor/Foundation").is_dir())
        (export / "OpenTuring/README.md").write_text("[missing](missing.lean)")
        with self.assertRaisesRegex(ValueError, "missing.lean"):
            check_document_links(export)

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
        with mock.patch.object(consumers.subprocess, "check_output", return_value=packages):
            with self.assertRaisesRegex(RuntimeError, "no OpenTuring source modules"):
                consumers.check_artifacts(self.work, source, "library", "CGB2", {})
            (self.work / "OpenTuring/build").rmdir()
            with self.assertRaisesRegex(RuntimeError, "missing source or build root"):
                consumers.check_artifacts(self.work, source, "library", "CGB2", {})


if __name__ == "__main__":
    unittest.main()
