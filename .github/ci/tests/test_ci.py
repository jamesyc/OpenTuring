"""Regression checks for publication routing (run from the repository root)."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import json
import re
import tempfile
import unittest
from unittest.mock import patch

import publication as ci
from check_consumers import CASES, expected_modules
from check_library import MACHINE_NAME
from library_graph import graph


class PublicationRouting(unittest.TestCase):
    def check_route(self, paths, machines=(), *, public=False):
        result = ci.route({Path(p) for p in paths})
        self.assertEqual({m["name"] for m in result["machines"]}, set(machines))
        self.assertEqual(result["public"], public)
        return result

    def test_documentation_and_audit_baseline(self):
        self.check_route(["README.md", "ZF155/paper/zf155.pdf", "ZF171/paper/zf171.tex",
                          "I3-276/docs/reproduction.md"])
        self.check_route(["ZF171/docs/axioms.txt"], ["ZF171"])

    def test_zf155_publication_inputs(self):
        for path in ("data/zf155.tm", "scripts/generate.py", "docs/axioms.txt",
                     "formalization/ZF155/Machine/Decoder.lean", "formalization/comparator.json"):
            with self.subTest(path=path):
                result = self.check_route([f"ZF155/{path}"], ["ZF155"])
                self.assertEqual(result["machines"][0]["project"], "ZF155/formalization")

    def test_guarded_hull_changes_reach_the_machine(self):
        # Other machines can adopt the same rules without changing this test.
        plan = ci.route({Path("OpenTuring/Calculus/GuardedHull/Schemes.lean")})
        self.assertTrue(plan["public"])
        self.assertIn("ZF155", {m["name"] for m in plan["machines"]})

    def test_packed_conversion_runs_outside_the_zf171_lake_project(self):
        module = "OpenTuring.Machine.Packed.BinaryTable"
        script = ci.ROOT / "ZF171/scripts/PackedConversion.lean"
        self.assertIn(module, ci.source_imports(script.read_text()))
        self.assertIn(module, ci.project_imports(Path("ZF171/formalization")))
        plan = ci.route({Path("OpenTuring/Machine/Packed/BinaryTable.lean")})
        self.assertIn("ZF171", {m["name"] for m in plan["machines"]})

        # Two real dependents, plus installation and provider sentinels.
        sentinels = {*ci.GIT_CASES, *(name for name, _ in CASES["host"])}
        self.assertCountEqual(plan["consumers"], {"binary-table", "machine"} | sentinels)
        self.assertTrue(plan["external"])
        self.assertEqual(plan["fixtures"], ci.route(None)["fixtures"])

    def test_mixed_consumer_edits_and_fallbacks(self):
        core = Path("OpenTuring/Machine/Packed/BinaryTable.lean")
        changed = ci.TESTS / dict(CASES["minimal"])["membership"]
        self.assertIn("membership", ci.route({core, changed})["consumers"])
        full = ci.route(None)["consumers"]
        for path in ("OpenTuring/Deleted.lean", ".github/tests/Machine/Removed.lean",
                     ".github/ci/import_layers.json", "OpenTuring/export.sh",
                     ".github/ci/OTAxiomCheck.lean", "lake-manifest.json"):
            with self.subTest(path=path):
                self.assertEqual(ci.route({core, Path(path)})["consumers"], full)
        with patch.object(ci, "expected_modules", side_effect=ValueError):
            self.assertEqual(ci.route({core})["consumers"], full)

    def test_external_suite_routing(self):
        for path in ("check_external.py", "external/NFExtension.lean"):
            plan = self.check_route([ci.CI / path])
            self.assertTrue(plan["external"])
            self.assertFalse(plan["consumers"] or plan["fixtures"])
        self.assertTrue(ci.route({ci.CI / "consumer_workspace.py"})["external"])
        self.assertFalse(ci.route({Path("README.md")})["external"])
        self.assertTrue(ci.route(None)["external"])

    def test_both_sides_of_machine_rename(self):
        self.check_route(["ZF171/formalization/Old.lean", "I3-276/formalization/New.lean"],
                         ["ZF171", "I3-276"])

    def test_standalone_machine(self):
        self.check_route(["I3-380/vendor/Foundation/lakefile.toml"])

    def test_shared_dependencies_follow_manifests(self):
        projects = ci.route(None)["machines"]
        consumers = [m["name"] for m in projects
                     if ci.VENDOR in ci.dependencies(Path(m["project"]))]
        self.assertIn("ZF171", consumers)
        self.assertIn("B279", consumers)
        self.check_route(["Vendor/Foundation/Proof.lean"], consumers, public=True)

    def test_fixtures(self):
        fixture = ".github/tests/RegisterMachine/Register.lean"
        self.assertEqual(self.check_route([fixture], public=True)["fixtures"], [fixture])
        self.assertTrue(self.check_route([".github/audit/tests/OwnershipFixtures/Foreign.lean"],
                                         public=True)["ownership"])

    def test_targeted_jobs(self):
        audit = self.check_route([".github/audit/contract_report.py"], public=True)
        self.assertTrue(audit["contracts"])
        self.assertFalse(audit["fixtures"] or audit["ownership"] or audit["consumers"])
        example = self.check_route([".github/tests/Machine/PartialRun.lean"], public=True)
        self.assertEqual(example["consumers"], ["run"])
        self.assertFalse(example["contracts"])
        benchmark = ".github/benchmarks/Replay.lean"
        self.assertEqual(self.check_route([benchmark], public=True)["fixtures"], [benchmark])
        self.check_route([".github/ci/check_consumers.py"])
        self.check_route([".github/ci/consumer_workspace.py"])
        self.assertEqual(set(ci.route(None)["consumers"]),
                         {name for group in ci.PUBLIC_GROUPS for name, _ in CASES[group]})

    def test_palomar_pins_and_project_choices(self):
        workflows = ci.ROOT / ".github/workflows"
        preflight = (workflows / "palomar-preflight.yml").read_text()
        check = (workflows / "check.yml").read_text()
        pin = re.search(r"submission\.yml@([0-9a-f]{40})", preflight)[1]
        self.assertIn("pipeline_commit: " + pin, preflight)
        self.assertIn("ref: " + pin, check)
        choices = re.search(r"options: \[([^\]]+)\]", preflight)[1]
        self.assertCountEqual([p.strip() for p in choices.split(",")],
                              ci.discover_projects(ci.machine_paths(ci.ROOT), include_core=False).keys())

    def test_consumer_paths_follow_fixture_routing(self):
        public = set(ci.route(None)["fixtures"])
        names = [name for cases in CASES.values() for name, _ in cases]
        self.assertEqual(len(names), len(set(names)))
        for group, cases in CASES.items():
            for name, fixture in cases:
                with self.subTest(group=group, case=name):
                    path = ci.TESTS / fixture
                    self.assertTrue((ci.ROOT / path).is_file(), path)
                    self.assertIn(str(path), public)

    def test_minimal_consumers_use_only_the_lean_distribution(self):
        edges = graph(ci.ROOT)
        for name, fixture in CASES["minimal"]:
            with self.subTest(case=name):
                self.assertTrue(expected_modules(edges, ci.ROOT / ci.TESTS / fixture, minimal=True))

    def test_cache_writers_and_readers_agree(self):
        def keys(project, role="build"):
            with patch.object(ci, "git", return_value=b""), redirect_stdout(StringIO()) as output:
                ci.cache_keys(Path(project), role)
            return dict(re.findall(r"^(\w+)_key=(.+)$", output.getvalue(), re.MULTILINE))

        core = keys(".")["owned"]
        self.assertEqual(keys(".", "reader"), {"core": core})
        self.assertEqual(keys(".", "consumer"), {})
        for name, project in ci.machine_projects().items():
            with self.subTest(machine=name):
                machine = keys(project)
                self.assertTrue(machine["owned"].startswith(f"{name}-"))
                if Path(".") in ci.dependencies(project):
                    self.assertEqual(machine["core"], core)
                else:
                    self.assertEqual(set(machine), {"owned"})

    def test_machine_name_policy_covers_every_project(self):
        for name in ci.machine_projects():
            self.assertIsNotNone(MACHINE_NAME.fullmatch(name), name)

    def test_empty_and_targeted_consumer_shards(self):
        self.assertEqual(ci.consumer_shards([]), [])
        selected = ci.route({Path(".github/tests/Theory/NFCS.lean")})["consumers"]
        self.assertEqual(ci.consumer_shards(selected),
                         [{"id": 1, "cases": ["nf-cs"], "git_cases": ["nf-cs"]}])

    def test_matrix_covers_all_machines_and_consumers_once(self):
        with redirect_stdout(StringIO()) as output:
            ci.plan("")
        plan = {key: json.loads(value) for key, value in
                (line.split("=", 1) for line in output.getvalue().splitlines())}
        self.assertCountEqual([m["name"] for m in plan["machines"]],
                              ["B279", "I0-387", "I3-276", "NF130", "NFCS149", "ZF155", "ZF159", "ZF171"])

        shards = plan["consumer_shards"]
        self.assertGreater(len(shards), 1)
        self.assertTrue(all(shard["cases"] for shard in shards))
        self.assertCountEqual([c for shard in shards for c in shard["cases"]], plan["consumers"])
        self.assertCountEqual([c for shard in shards for c in shard["git_cases"]], ["run", "nf", "nf-cs"])
        for shard in shards:
            self.assertLessEqual(set(shard["git_cases"]), set(shard["cases"]))

    def test_nf130_is_a_core_job_not_a_comparator_project(self):
        for path in ("NF130/scripts/replay.py",
                     "OpenTuring/RegisterMachine/CantorStack/Postfix.lean"):
            with self.subTest(path=path):
                machines = {row["name"]: row["project"] for row in ci.route({Path(path)})["machines"]}
                self.assertEqual(machines.get("NF130"), "NF130/formalization")
                self.assertNotIn("PA196", machines)
        self.assertFalse((ci.ROOT / "NF130/formalization/comparator.json").exists())

    def test_unknown_input_and_dispatch(self):
        result = ci.route(None)
        self.assertEqual(ci.route({Path(".github/workflows/check.yml")}), result)
        self.assertNotIn("I3-380", {m["name"] for m in result["machines"]})
        self.assertIn("I3-380", ci.machine_projects())  # Standalone registration is unchanged.


class ImportAffectedRouting(unittest.TestCase):
    """Small source repositories make the dependency decisions observable."""

    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name).resolve()
        root_patch = patch.object(ci, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        self.write("OpenTuring/Base.lean", "module\nimport Std\n")
        self.write("OpenTuring/Derived.lean", "module\npublic import OpenTuring.Base\n")
        self.write("OpenTuring/Unrelated.lean", "module\nimport Std\n")
        self.write("OpenTuring/Unused.lean", "module\nimport Std\n")
        self.write(".github/tests/Logic/Interface.lean", "module\nimport OpenTuring.Base\n")
        self.machine("Direct", "OpenTuring.Derived")
        self.machine("Second", "OpenTuring.Base")
        self.machine("Separate", "OpenTuring.Unrelated")
        self.machine("Independent", "Std", core=False)

    def write(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)

    def machine(self, name, imported, *, core=True):
        self.write(f"{name}/scripts/check.sh", "#!/bin/sh\n")
        self.write(f"{name}/formalization/comparator.json", "{}")
        self.write(f"{name}/formalization/lakefile.toml", f'name = "{name}"\n[[lean_lib]]\nname = "Consumer"\n')
        packages = []
        if core:
            packages += [{"type": "path", "dir": "../.."}, {"type": "path", "dir": "../../Vendor"}]
        self.write(f"{name}/formalization/lake-manifest.json", json.dumps({"packages": packages}))
        self.write(f"{name}/formalization/Consumer.lean", f"module\nimport {imported}\n")

    def check_change(self, *paths, machines=()):
        result = ci.route({Path(path) for path in paths})
        self.assertEqual({machine["name"] for machine in result["machines"]}, set(machines))
        self.assertTrue(result["public"])
        self.assertTrue(result["ownership"])
        self.assertEqual(result["fixtures"], [".github/tests/Logic/Interface.lean"])
        return result

    def test_direct_and_indirect_machine_imports(self):
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second"})
        self.check_change("OpenTuring/Unrelated.lean", machines={"Separate"})

    def test_missing_script_or_comparator_cannot_drop_a_machine(self):
        (self.root / "Direct/scripts/check.sh").unlink()
        with self.assertRaisesRegex(ValueError, "Missing scripts/check.sh.*Direct"):
            ci.route(None)
        self.write("Direct/scripts/check.sh", "")
        (self.root / "Direct/formalization/comparator.json").unlink()
        with self.assertRaisesRegex(ValueError, "missing comparator.json.*Direct"):
            ci.route(None)

    def test_core_harness_cannot_silently_disappear_or_claim_comparator(self):
        paths = {Path("Core/formalization/lakefile.toml"), Path("Core/scripts/check-partial.sh")}
        with self.assertRaisesRegex(ValueError, "Missing scripts/check.sh.*Core"):
            ci.discover_projects(paths)
        paths.add(Path("Core/scripts/check.sh"))
        self.assertEqual(ci.discover_projects(paths), {"Core": Path("Core/formalization")})
        paths.add(Path("Core/formalization/comparator.json"))
        with self.assertRaisesRegex(ValueError, "both a core-only harness and Comparator"):
            ci.discover_projects(paths)

    def test_same_line_import_and_minimal_closure(self):
        path = "Direct/formalization/Consumer.lean"
        self.write(path, "module import Std import OpenTuring.Unused\n")
        self.check_change("OpenTuring/Unused.lean", machines={"Direct"})
        edges = {"OpenTuring.Unused": {"Mathlib.Data.Nat.Basic"}}
        with self.assertRaisesRegex(ValueError, "Mathlib"):
            expected_modules(edges, self.root / path, minimal=True)
        edges["OpenTuring.Unused"] = {"Std"}
        self.assertEqual(expected_modules(edges, self.root / path, minimal=True), {"OpenTuring.Unused"})

    def test_escaped_import_keeps_affected_machine(self):
        self.write("Separate/formalization/Consumer.lean", "module\nimport «OpenTuring».«Base»\n")
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second", "Separate"})

    def test_direct_local_package_change_reaches_its_consumers(self):
        manifest = self.root / "Separate/formalization/lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"].append({"type": "path", "dir": "../../Direct/formalization"})
        manifest.write_text(json.dumps(data))
        result = ci.route({Path("Direct/formalization/Consumer.lean")})
        self.assertEqual({m["name"] for m in result["machines"]}, {"Direct", "Separate"})
        self.assertFalse(result["public"])
        inputs, outputs = ci.layers(Path("Separate/formalization"))["machine"]
        dependency = Path("Direct/formalization")
        self.assertIn(dependency, inputs)
        self.assertIn(dependency, outputs)

    def test_unused_component_still_runs_full_public_checks(self):
        self.check_change("OpenTuring/Unused.lean")

    def test_reverse_import_cycles_and_comments(self):
        self.write("OpenTuring/Base.lean", "module\nimport OpenTuring.Derived\n")
        self.write("Separate/formalization/Consumer.lean",
                   'module\nimport OpenTuring.Unrelated\n/- import OpenTuring.Base -/\ndef note := "import OpenTuring.Derived"\n')
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second"})

    def test_deleted_unknown_and_build_input_fallbacks(self):
        consumers = {"Direct", "Second", "Separate"}
        for changed in ("OpenTuring/Deleted.lean", "OpenTuring/settings.json", "lakefile.toml", "lean-toolchain"):
            self.check_change(changed, machines=consumers)
        # Cached bytecode cannot make a removed source module safe to narrow.
        self.write(".lake/build/lib/lean/OpenTuring/Deleted.olean", "stale")
        self.check_change("OpenTuring/Deleted.lean", machines=consumers)

    def test_both_sides_of_component_rename_trigger_fallback(self):
        self.check_change("OpenTuring/OldName.lean", "OpenTuring/Derived.lean",
                          machines={"Direct", "Second", "Separate"})

    def test_library_directory_rename_selects_every_publication_check(self):
        result = self.check_change("Turing/Base.lean", "OpenTuring/Base.lean",
                                   machines={"Direct", "Second", "Separate"})
        self.assertEqual(result, ci.route(None))

    def test_declared_source_directory_outside_project(self):
        self.write("Separate/formalization/lakefile.toml",
                   'name = "Separate"\n[[lean_lib]]\nname = "Extra"\nsrcDir = "../source"\n')
        self.write("Separate/source/Extra.lean", "module\nimport OpenTuring.Base\n")
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second", "Separate"})

    def test_sibling_lean_scripts_use_the_same_import_graph(self):
        self.write("Separate/scripts/aux/Replay.lean", "module\nmeta import OpenTuring.Derived\n")
        self.write("Direct/scripts/.lake/build/Old.lean", "module\nimport OpenTuring.Unused\n")
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second", "Separate"})
        self.check_change("OpenTuring/Unused.lean")
        self.write("Separate/scripts/aux/Replay.lean", "/- unterminated header")
        self.check_change("OpenTuring/Unused.lean", machines={"Separate"})

    def test_transitive_local_package_imports(self):
        manifest = self.root / "Separate/formalization/lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"].append({"type": "path", "dir": "../../LocalSupport"})
        manifest.write_text(json.dumps(data))
        self.write("LocalSupport/lakefile.toml", 'name = "LocalSupport"\n[[lean_lib]]\nname = "Support"\n')
        self.write("LocalSupport/Support.lean", "module\nimport OpenTuring.Base\n")
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second", "Separate"})

    def test_dynamic_or_unreadable_layout_keeps_its_consumer(self):
        self.write("Separate/formalization/lakefile.lean", "import Lake\n")
        self.check_change("OpenTuring/Unused.lean", machines={"Separate"})
        (self.root / "Separate/formalization/lakefile.lean").unlink()
        self.write("Separate/formalization/Consumer.lean", "/- unfinished import")
        self.check_change("OpenTuring/Unused.lean", machines={"Separate"})

    def test_shared_provider_without_openturing_does_not_enter_matrix(self):
        self.write("Independent/formalization/lake-manifest.json",
                   '{"packages":[{"name":"Foundation","type":"path","dir":"../../Vendor"}]}')
        self.assertCountEqual([row["name"] for row in ci.route(None)["machines"]],
                              ["Direct", "Second", "Separate"])
        self.check_change("Vendor/Foundation/Proof.lean", machines={"Direct", "Second", "Separate"})

    def test_unknown_manifest_does_not_make_a_machine_standalone(self):
        manifest = self.root / "Direct/formalization/lake-manifest.json"
        for contents in ("{", '{"packages": {}}', '{"packages":[{"type":"other"}]}',
                         '{"packages":[{"type":"path","name":"OpenTuring","dir":"../"}]}'):
            with self.subTest(contents=contents):
                manifest.write_text(contents)
                self.check_change("OpenTuring/Unused.lean", machines={"Direct"})
        manifest.unlink()
        self.check_change("OpenTuring/Unused.lean", machines={"Direct"})
        self.assertCountEqual([row["name"] for row in ci.route(None)["machines"]],
                              ["Direct", "Second", "Separate"])

    def test_unreadable_shared_graph_falls_back(self):
        self.write("OpenTuring/Derived.lean", "/- unfinished import")
        self.check_change("OpenTuring/Base.lean", machines={"Direct", "Second", "Separate"})

    def test_changed_machine_is_kept_when_shared_component_is_unrelated(self):
        self.check_change("OpenTuring/Unused.lean", "Direct/formalization/Consumer.lean", machines={"Direct"})


if __name__ == "__main__":
    unittest.main()
