"""Check exported contracts and real consumers against metadata-only API edits."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
(ROOT / ".lake").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(prefix="contract-audit-", dir=ROOT / ".lake") as temporary:
    work = Path(temporary)
    (work / "ContractFixtures").mkdir()
    fixtures = {
        "Good": "public theorem OpenTuring.ContractTest.reflexive (n : Nat) : n = n := rfl\n",
        "Bad": "public axiom OpenTuring.ContractTest.untrusted : False\n",
    }
    for name, declaration in fixtures.items():
        source = work / "ContractFixtures" / (name + ".lean")
        source.write_text("module\nimport Std\n" + declaration)
        subprocess.run(["lean", "-R", str(work), "-o", str(source.with_suffix(".olean")), str(source)], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    for name, accepted in [("Good", True), ("Bad", False)]:
        result = subprocess.run(["lean", "--run", ".github/audit/ModuleContracts.lean", "ContractFixtures." + name],
                                cwd=ROOT, env=env, text=True, capture_output=True)
        if (result.returncode == 0) != accepted:
            raise SystemExit(f"Unexpected {name} audit outcome:\n{result.stdout}\n{result.stderr}")
        if accepted:
            report = json.loads(result.stdout)
            if not report["declarations"] or report["declarations"][0]["axioms"]:
                raise SystemExit("Accepted fixture did not produce its actual axiom-free declaration")
        elif "forbidden axioms" not in result.stdout + result.stderr:
            raise SystemExit("Negative fixture failed for a reason other than its forbidden axiom")
print("Public contract audit accepts an ordinary proof and rejects an added axiom.")

# Every variant has the SAME module name and declaration bodies. Only exported
# metadata differs, so a signature-only audit cannot distinguish these contracts.
base = """public class OpenTuring.ContractTest.Chosen where
  value : Nat
@[expose, instance_reducible] public def OpenTuring.ContractTest.chosen : OpenTuring.ContractTest.Chosen := ⟨7⟩
@[expose] public def OpenTuring.ContractTest.same (n : Nat) := n
public theorem OpenTuring.ContractTest.same_eq (n : Nat) : OpenTuring.ContractTest.same n = n := rfl
"""
variants = {
    "plain": "",
    "instance": "attribute [instance] OpenTuring.ContractTest.chosen\n",
    "priority": "attribute [instance 200] OpenTuring.ContractTest.chosen\n",
    "scoped": "namespace OpenTuring.ContractTest\nattribute [scoped instance] chosen\nend OpenTuring.ContractTest\n",
    "simp": "attribute [simp] OpenTuring.ContractTest.same_eq\n",
    "reducible": "attribute [reducible] OpenTuring.ContractTest.same\n",
    "notation": 'namespace OpenTuring.ContractTest\nscoped notation "contractSeven" => OpenTuring.ContractTest.same 7\nend OpenTuring.ContractTest\n',
}
reports = {}
with tempfile.TemporaryDirectory(prefix="contract-metadata-", dir=ROOT / ".lake") as temporary:
    for variant, attributes in variants.items():
        work = Path(temporary) / variant
        (work / "ContractFixtures").mkdir(parents=True)
        source = work / "ContractFixtures" / "Metadata.lean"
        source.write_text("module\npublic import Std\n" + base + attributes)
        subprocess.run(["lean", "-R", str(work), "-o", str(source.with_suffix(".olean")), str(source)], check=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        result = subprocess.run(["lean", "--run", ".github/audit/ModuleContracts.lean", "ContractFixtures.Metadata"],
                                cwd=ROOT, env=env, text=True, capture_output=True, check=True)
        reports[variant] = json.loads(result.stdout)
        consumer = work / "Consumer.lean"
        consumer.write_text("module\nimport ContractFixtures.Metadata\n" +
                            "example : OpenTuring.ContractTest.Chosen := inferInstance\n")
        result = subprocess.run(["lean", str(consumer)], env=env, text=True, capture_output=True)
        if (result.returncode == 0) != (variant in {"instance", "priority"}):
            raise SystemExit(f"Unexpected instance consumer result for {variant}: {result.stdout}{result.stderr}")
        if variant == "scoped":
            consumer.write_text("module\nimport ContractFixtures.Metadata\nopen scoped OpenTuring.ContractTest\n" +
                                "example : OpenTuring.ContractTest.Chosen := inferInstance\n")
            subprocess.run(["lean", str(consumer)], env=env, check=True)
    # An attribute exported by another module belongs to that module, even when
    # both modules are imported in one audit process.
    work = Path(temporary) / "plain"
    registration = work / "ContractFixtures" / "Registration.lean"
    registration.write_text("module\npublic import ContractFixtures.Metadata\n" +
                            "attribute [instance] OpenTuring.ContractTest.chosen\n")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    subprocess.run(["lean", "-R", str(work), "-o", str(registration.with_suffix(".olean")), str(registration)], env=env, check=True)
    result = subprocess.run(["lean", "--run", ".github/audit/ModuleContracts.lean",
                             "ContractFixtures.Metadata", "ContractFixtures.Registration"],
                            cwd=ROOT, env=env, text=True, capture_output=True, check=True)
    original, registered = map(json.loads, result.stdout.splitlines())
    if original != reports["plain"] or not registered["instances"]:
        raise SystemExit("Export metadata leaked between components in the same audit batch")
    # Actual declaration signatures and bodies are unchanged in the first case.
    if reports["plain"]["declarations"] != reports["instance"]["declarations"]:
        raise SystemExit("Instance fixture changed declarations; it does not isolate export metadata")
    for variant, field in [("instance", "instances"), ("scoped", "instances"),
                           ("simp", "simp_sets"), ("reducible", "reducibility"),
                           ("notation", "syntax")]:
        if reports[variant][field] == reports["plain"][field]:
            raise SystemExit(f"Audit missed {variant} metadata in {field}")
    if reports["instance"]["instances"] == reports["priority"]["instances"]:
        raise SystemExit("Audit missed changed instance priority")
print("Contracts distinguish instance registration/priority/scope, simp, reducibility, and notation; actual instance consumers agree.")
