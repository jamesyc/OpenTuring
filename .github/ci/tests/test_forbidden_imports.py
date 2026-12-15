"""Source-only regression tests for scoped negative controls. CI also runs the actual Lean twins."""
import json
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_forbidden_imports as guards
from check_library import caller_import_errors
from library_graph import graph, imports, negative_imports


class ForbiddenImports(unittest.TestCase):
    def test_real_controls_preserve_imports_and_existing_targets(self):
        edges = graph(guards.ROOT)
        foundation_free = 0
        for fixture in guards.GUARDED:
            with self.subTest(fixture=fixture):
                source = (guards.ROOT / fixture).read_text()
                target, twin = guards.negative_twin(source, edges)
                original = list(negative_imports(source))
                self.assertTrue(original)
                foundation_free += "Foundation" in original
                self.assertEqual(imports(twin), imports(source))
                self.assertEqual(list(negative_imports(twin)), [target, *original])
        self.assertGreater(foundation_free, 0, "expected a real whole-package import ban")

    def test_a_whole_package_ban_is_not_an_exact_module_ban(self):
        source = "module\nimport OpenTuring.A\n" + guards.GUARD + "Foundation\n"
        edges = {"OpenTuring.A": {"OpenTuring.B"}, "OpenTuring.B": {"Foundation.Submodule"}}
        with self.assertRaisesRegex(ValueError, "Foundation.Submodule"):
            guards.negative_twin(source, edges)
        edges["OpenTuring.B"] = {"FoundationTools.Submodule"}
        guards.negative_twin(source, edges)
        edges["OpenTuring.B"] = {"Foundation.Other"}
        guards.negative_twin(source.replace("Foundation", "Foundation.Submodule"), edges)

    def test_package_check_also_covers_fixtures_without_mutation_controls(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture = root / ".github/tests/Another.lean"
            fixture.parent.mkdir(parents=True)
            for provider in ("Mathlib", "Foundation"):
                with self.subTest(provider=provider):
                    source = "module\nimport OpenTuring.A\n" + guards.GUARD + provider + "\n"
                    fixture.write_text(source)
                    edges = {"OpenTuring.A": {provider + ".Sub"}}
                    self.assertEqual(caller_import_errors(root, edges),
                                     [f".github/tests/Another.lean: forbidden package dependency {provider}.Sub"])
                    fixture.write_text(source.replace(provider, provider + ".Other"))
                    self.assertEqual(caller_import_errors(root, edges), [])

    def test_original_is_only_reused_by_the_suite(self):
        with patch.object(guards, "check_lean") as run:
            guards.check([guards.GUARDED[0]])
            original, mutant = run.call_args_list
            self.assertEqual(len(original.args), 1)
            self.assertEqual(len(mutant.args), 2)
            run.reset_mock()
            guards.check([guards.GUARDED[0]], mutant_only=True)
            self.assertEqual(run.call_args_list, [mutant])

    def test_mutation_cannot_repair_a_nonfatal_assertion(self):
        source = "module\nimport OpenTuring.A\nassert_not_imported OpenTuring.B\n"
        with self.assertRaisesRegex(ValueError, "scoped"):
            guards.negative_twin(source, {"OpenTuring.A": set()})

    def test_unrelated_fixtures_never_launch_lean(self):
        with patch.object(guards, "check_lean") as run:
            guards.check([".github/tests/Logic/Membership.lean"])
            run.assert_not_called()

    def test_an_unrelated_failure_or_a_warning_is_not_a_negative_control(self):
        expected = "the module 'OpenTuring.A' is (transitively) imported via\nOpenTuring.B"
        for status, severity, text in [(1, "error", "missing object file"), (0, "warning", expected),
                                       (1, "error", expected.replace(".A'", ".Other'"))]:
            with self.subTest(status=status, text=text), patch.object(subprocess, "run") as run:
                run.return_value = subprocess.CompletedProcess(
                    [], status, json.dumps({"severity": severity, "data": text}), "")
                with self.assertRaisesRegex(RuntimeError, "only the import error"):
                    guards.check_lean("module", "OpenTuring.A")
