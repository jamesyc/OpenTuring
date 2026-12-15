"""Check the source scanner on syntax that changes dependency classification."""
from pathlib import Path
import tempfile
import unittest

from check_consumers import lake_jobs
from check_library import MACHINE_NAME, caller_import_errors, check
from library_graph import build_times, component_report, closure, graph, import_entries, imports, negative_imports


class ImportScanner(unittest.TestCase):
    def test_machine_policy_accepts_theories_but_not_numbered_machines(self):
        for name in ("NFCS149", "nfcs-149", "NF_CS_149", "NF132", "NFU_149", "ZF155", "I3-276"):
            self.assertRegex(name, MACHINE_NAME)
        for name in ("NF", "NFU", "NFCS", "NF.CantorianSets", "NF.FiniteAxioms.Core", "CGB2"):
            self.assertNotRegex(name, MACHINE_NAME)
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n-- NFCS149\n")
            with self.assertRaisesRegex(SystemExit, "machine-specific name NFCS149"):
                check(root)

    def test_indirect_theory_import_cannot_leak_into_the_pure_finite_core(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            nf = root / "OpenTuring/Theory/NF"
            (nf / "FiniteAxioms").mkdir(parents=True)
            (nf / "CantorianSets.lean").write_text("module\nimport Std\n")
            (nf / "Bridge.lean").write_text("module\nimport OpenTuring.Theory.NF.CantorianSets\n")
            (nf / "FiniteAxioms/CoreCompleteness.lean").write_text(
                "module\nimport OpenTuring.Theory.NF.Bridge\n")
            with self.assertRaisesRegex(SystemExit, "CoreCompleteness -> .*Bridge -> .*CantorianSets"):
                check(root)

    def test_job_count_includes_cached_work_without_calling_it_a_build(self):
        self.assertEqual(lake_jobs(["✔ [2/5] Built OpenTuring.A (3s)", "⚠ [3/5] Replayed OpenTuring.B",
                                    "✔ [4/5] Built Consumer (1s)", "Build completed successfully (5 jobs)."]),
                         (5, 2, 1))
        self.assertEqual(lake_jobs(["Build completed successfully (5 jobs)."]), (5, 0, 0))

    def test_component_timings_exclude_cache_and_count_shared_imports_once(self):
        times = build_times(["✔ [1/4] Built OpenTuring.A (900ms)", "✔ [2/4] Built OpenTuring.B (2.1s)",
                             "⚠ [3/4] Replayed OpenTuring.C (3s)", "✔ [4/4] Built Foundation.F (5s)"])
        self.assertEqual(times, {"OpenTuring.A": .9, "OpenTuring.B": 2.1})
        edges = {"OpenTuring.A": {"Foundation.F"}, "OpenTuring.B": {"OpenTuring.A"},
                 "OpenTuring.C": {"OpenTuring.B", "OpenTuring.A"}, "OpenTuring.D": {"OpenTuring.C"}}
        report = component_report(edges, times, ["OpenTuring.C"])
        self.assertIn("`OpenTuring.C` | 3 | 1 | Foundation | 2 | 3.00s", report)
        self.assertIn("| 0 | —", component_report(edges, {}, ["OpenTuring.A"]))

    def test_imports_share_lines_and_stop_at_the_first_declaration(self):
        self.assertEqual(imports("module import Std import Lean\n"), ["Std", "Lean"])
        self.assertEqual(imports("module\nimport Std /- notes -/ public meta import Lean"), ["Std", "Lean"])
        self.assertEqual(imports("prelude import Init\ndef x := 1\nimport Fake"), ["Init"])
        with self.assertRaises(ValueError):
            imports("module import OpenTuring.«unsupported.path»")

    def test_comments_modifiers_whitespace_and_strings(self):
        text = '''module
  public /- outer /- import False.Nested -/ -/ import OpenTuring.Real
meta import all\n  Lean.Elab.Command
-- import False.Line
/-!\nimport False.Documentation\n-/
def text := "import False.String"
def raw := r##"\nimport False.Raw\n"##
'''
        self.assertEqual(import_entries(text), [("OpenTuring.Real", False), ("Lean.Elab.Command", True)])
        self.assertEqual(import_entries('module import Std /- import all Hidden -/'), [("Std", False)])

    def test_escaped_and_same_line_header_imports(self):
        self.assertEqual(imports("module public meta import «OpenTuring».«Base» import Std"),
                         ["OpenTuring.Base", "Std"])
        self.assertEqual(imports("module import Std\ndef guillemet := '«'"), ["Std"])
        with self.assertRaises(ValueError):
            imports("module import OpenTuring.???")

    def test_unclosed_comment_is_an_error(self):
        with self.assertRaises(ValueError):
            imports("/- unfinished import OpenTuring.Fake")

    def test_closure_respects_external_boundaries(self):
        edges = {"OpenTuring.A": {"Std"}, "OpenTuring.B": {"OpenTuring.A"},
                 "OpenTuring.C": {"OpenTuring.B", "Mathlib.Data.Nat.Basic"}}
        self.assertEqual(closure(edges, ["OpenTuring.B"]), {"OpenTuring.A", "OpenTuring.B", "Std"})
        self.assertEqual(closure(edges, ["OpenTuring.C"]),
                         {"OpenTuring.A", "OpenTuring.B", "OpenTuring.C", "Std", "Mathlib.Data.Nat.Basic"})

    def test_graph_reads_each_module(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\n  import Std\n")
            self.assertEqual(graph(root), {"OpenTuring.A": {"Std"}})

    def test_negative_targets_include_continuations_but_not_quoted_or_commented_text(self):
        source = '''module
-- assert_not_imported OpenTuring.Comment
/-! /- note -/ assert_not_imported OpenTuring.Doc -/
def note := "assert_not_imported OpenTuring.Text"
def raw := r##"
assert_not_imported OpenTuring.Raw
"##
set_option warningAsError true in
assert_not_imported Mathlib /- nested /- note -/ -/ OpenTuring.Real
  -- continuation
  «OpenTuring».«AlsoReal» OpenTuring.Third
open OpenTuring.NotAModule
assert_not_imported
  Turing.Deleted
'''
        self.assertEqual(list(negative_imports(source)),
                         ["Mathlib", "OpenTuring.Real", "OpenTuring.AlsoReal", "OpenTuring.Third", "Turing.Deleted"])

    def test_negative_targets_must_exist_as_sources_not_artifacts(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n")
            (root / "OpenTuring/B.lean").write_text(
                "module\nimport Std\nassert_not_imported OpenTuring.LibraryTypo\n")
            (root / "OpenTuring/Deleted.olean").touch()
            (root / "Consumer.lean").write_text(
                "module\nimport Std\nassert_not_imported Mathlib OpenTuring.A\n"
                "  OpenTuring.Deleted «Turing».Old\n")
            machine = root / "I3-276/formalization"
            (machine / "I3_276").mkdir(parents=True)
            (machine / "lakefile.toml").touch()
            (machine / "Challenge.lean").write_text("module\n")
            (machine / "Consumer.lean").write_text(
                "module\nassert_not_imported Challenge Solution I3_276.Gone\n")
            with self.assertRaises(SystemExit) as error:
                check(root)
            self.assertCountEqual([s.split()[-1] for s in str(error.exception).splitlines()],
                                  ["OpenTuring.LibraryTypo", "OpenTuring.Deleted", "Turing.Old",
                                   "Solution", "I3_276.Gone"])

    def test_stale_artifact_cannot_hide_a_deleted_caller_import(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n")
            (root / "Consumer.lean").write_text(
                "module\nimport OpenTuring.A\nimport «OpenTuring».«Deleted»\n")
            cache = root / ".lake/build/lib/lean/OpenTuring"
            cache.mkdir(parents=True)
            (cache / "Deleted.olean").write_bytes(b"stale compiled artifact")
            (cache / "Ignored.lean").write_text("module\nimport OpenTuring.CacheOnly\n")
            self.assertEqual(caller_import_errors(root, graph(root)),
                             ["Consumer.lean: missing component OpenTuring.Deleted"])

    def test_removed_project_import_is_rejected_even_with_cached_artifacts(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n")
            cache = root / ".lake/build/lib/lean/Turing"
            cache.mkdir(parents=True)
            (cache / "A.olean").write_bytes(b"stale compiled artifact")
            consumer = root / "Consumer.lean"
            for old_import in ("Turing.A", "«Turing».«A»"):
                with self.subTest(imported=old_import):
                    consumer.write_text(f"module\nimport {old_import}\n")
                    self.assertEqual(caller_import_errors(root, graph(root)),
                                     ["Consumer.lean: removed project import Turing.A; use OpenTuring"])
            consumer.write_text("module\nimport Mathlib.Computability.TuringMachine.Tape\n")
            self.assertEqual(caller_import_errors(root, graph(root)), [])

    def test_standalone_machine_cannot_use_a_globally_present_module(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n")
            machine = root / "Machine"
            project = machine / "formalization"
            project.mkdir(parents=True)
            manifest = project / "lake-manifest.json"
            manifest.write_text('{"packages": []}')
            (project / "Solution.lean").write_text("module\nimport «OpenTuring».A\n")
            scripts = machine / "scripts"
            scripts.mkdir()
            (scripts / "Printer.lean").write_text("module\nimport OpenTuring.A\n")
            self.assertEqual(sorted(caller_import_errors(root, graph(root))), [
                "Machine/formalization/Solution.lean: OpenTuring is absent from Machine/formalization/lake-manifest.json",
                "Machine/scripts/Printer.lean: OpenTuring is absent from Machine/formalization/lake-manifest.json",
            ])
            manifest.write_text('{"packages": [{"name": "OpenTuring", "type": "path", "dir": "../.."}]}')
            self.assertEqual(caller_import_errors(root, graph(root)), [])

    def test_nested_package_cannot_fall_back_to_outer_manifest(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "OpenTuring").mkdir()
            (root / "OpenTuring/A.lean").write_text("module\nimport Std\n")
            machine = root / "Machine"
            nested = machine / "nested"
            nested.mkdir(parents=True)
            (machine / "lake-manifest.json").write_text('{"packages": [{"name": "OpenTuring"}]}')
            (nested / "lakefile.toml").write_text('name = "Nested"\n')
            (nested / "Consumer.lean").write_text("module\nimport OpenTuring.A\n")
            manifest = nested / "lake-manifest.json"
            diagnostic = ["Machine/nested/Consumer.lean: missing or malformed Lake manifest "
                          "Machine/nested/lake-manifest.json"]
            self.assertEqual(caller_import_errors(root, graph(root)), diagnostic)
            manifest.write_text('{"packages": [null]}')
            self.assertEqual(caller_import_errors(root, graph(root)), diagnostic)


if __name__ == "__main__":
    unittest.main()
