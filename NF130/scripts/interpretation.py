"""Replay the optional pure-NF interpretation against a locally supplied release.

From NF130/formalization, after lake build NF130:
  lake env python3 ../scripts/interpretation.py Pure_NF_130.zip --out NEW_DIR

No dependency is fetched; no generated dependency belongs in a source export.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "https://github.com/wlad-svennik/notes/tree/b09ba648e2c780902baed22d7158aa87188dd950/nf-bb130"
OUTER = "3c6cbbe5f55b3f7faf7d7e50191357b029080ef1416c962bfa258e5ffe277138"
INNER = "1068bc5a40e3e2a7db8270a686db68b305edb10cf74fd33eb441872ed700fb93"
DEPS = [
    "ConNF/NF/" + m for m in
    "NFModel Hailperin NFUCut NFUArith NFULadder NFUSat NFUSound NFUHartogs NFUConstr".split()
] + ["Host", "HostTerm", "NFUTerm"]
# NFModel's original transitive imports served a much larger model construction.
# This subset suffices for its finite fields and the selected term-model proof.
IMPORTS = ["Mathlib.Tactic." + t for t in ("Tauto", "Ring", "NormNum", "FinCases")]
IMPORTS += ["Mathlib.Data.Nat.Pairing"]


def checked(data, digest):
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Wrong release: expected SHA256 {digest}; see {SOURCE}")
    return ZipFile(BytesIO(data))


def port(module, text):
    if module == "ConNF/NF/NFModel":
        text, n = re.subn(r"(?m)^(?:public import Mathlib\.[\w.]+\n)+",
                          "".join(f"public import {m}\n" for m in IMPORTS), text)
        if n != 1:
            raise ValueError("unexpected NFModel imports")
    elif module in {"Host", "ConNF/NF/NFUCut"}:
        text = text.replace("import Mathlib.Tactic\n", "import ConNF.NF.NFModel\n")
        if module == "Host":
            # Separate the five order-sensitive separation premises in exists_stage.
            left, right = text.index("theorem exists_stage "), text.index("theorem stageDef_unique ")
            text = text[:left] + text[left:right].replace("(by hdef)", "(by as_aux_lemma => hdef)") + text[right:]
    elif module == "HostTerm":
        # The only intervals used here are i < 32.
        options = " ∨ ".join(f"i = {i}" for i in range(32))
        cases = " | ".join(["rfl"] * 32)
        text = text.replace("    interval_cases i",
                            f"    have hs : {options} := by omega\n    rcases hs with {cases}")
    elif module == "NFUTerm":
        text = text.replace("  nlinarith [Nat.zero_le x, Nat.zero_le y]",
                            "  by_cases h : 0 < x + y\n"
                            "  · have e := Nat.mul_le_mul_left (x + y) (show 1 ≤ x + y from h)\n"
                            "    rw [Nat.mul_one] at e\n"
                            "    omega\n"
                            "  · omega")
    return text


# Split long units only at closed section boundaries to limit peak RAM.
# All theorem statements are retained; see port() for tactic substitutions.
def split(module, text):
    cuts = {"ConNF/NF/NFUHartogs": [1691, 3988, 6090], "ConNF/NF/NFUConstr": [2208, 4334, 6111],
            "Host": [777, 1333, 1932, 2243, 2697, 3351, 3956, 4671, 5119, 5677, 6390, 6826, 7462, 8096],
            "HostTerm": [701, 1437, 2147, 2932, 3555, 4128],
            "NFUTerm": [537, 1357, 2064, 2579, 3086]}
    if module not in cuts:
        yield module, text
        return
    lines = text.splitlines(keepends=True)
    start, prefix = 0, ""
    for k, stop in enumerate(cuts[module], 1):
        name = module + "Part" + str(k)
        body = prefix + "".join(lines[start:stop])
        entry = name.replace("/", ".")
        if module.startswith("ConNF/"):
            body += "\nend Model\nend NFUCut\n"
            prefix = f"module\npublic import {entry}\n" + text[text.index("set_option autoImplicit"):text.index(" [hinf : Fact M.Infinity]")] + " [hinf : Fact M.Infinity]\n"
        else:
            prefix = f"import {entry}\nset_option autoImplicit false\n"
        if module == "Host" and stop == 2243:
            body += "\nend Host\n"
            prefix += "namespace Host\nvariable (H : Host)\n"
        yield name, body
        start = stop
    yield module, prefix + "".join(lines[start:])


def prepare(archive, out):
    modules = []
    with checked(archive.read_bytes(), OUTER) as outer:
        inner = outer.read("Pure_NF_130/NF_CS_Full_Lean.zip")
    with checked(inner, INNER) as source:
        for module in DEPS:
            name = module + ".lean"
            target = out / name
            target.parent.mkdir(exist_ok=True, parents=True)
            text = source.read("NF_CS_Full_Lean/lean/" + name).decode()
            for unit, content in split(module, port(module, text)):
                (out / (unit + ".lean")).write_text(content, encoding="utf-8")
                modules.append(unit)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--logic-only", action="store_true",
                        help="check the six-rule equivalence only, not machine calibration")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    units = prepare(args.archive, out)
    lean = ["lean", "-j1", "-M1350", "-DElab.async=false"]
    env = dict(os.environ)
    original = env["LEAN_PATH"].split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + [str(Path(p).resolve()) for p in original if p])
    if "version 4.36.0," not in subprocess.check_output(["lean", "--version"], text=True):
        raise RuntimeError("Use Lean 4.36.0 under the supplied Lake environment")
    for module in units:
        if module.startswith(("Host", "NFUTerm")):
            lean = ["lean", "-j1", "-M2900", "-DElab.async=false"]
        print("Checking", module, flush=True)
        subprocess.run(lean + ["--root=" + str(out), "-o", str(out / (module + ".olean")),
                               str(out / (module + ".lean"))], env=env, check=True)
    check_adapters(out, env, logic_only=args.logic_only)


def check_adapters(out, env, *, logic_only):
    (out / "NF130Bridge").mkdir()
    # Final clients combine machine simulation, the NF adapter and the external cut.
    lean = ["lean", "-j1", "-M2900", "-DElab.async=false"]
    modules = ["Input", "Output", "Reverse"]
    targets = {"NF130Bridge.generated_iff_refutable": "NF130.Calculus.Generated 2 ↔ Provable .bot"}
    if not logic_only:
        modules.append("EndToEnd")
        targets["NF130.halting_iff_refutable"] = "NF130.machine.Halts ↔ Provable .bot"
        targets["NF130.nonhalting_iff_consistent"] = "¬ NF130.machine.Halts ↔ Consistent"
    for module in modules:
        print("Checking NF130Bridge." + module, flush=True)
        stem = Path("NF130Bridge") / module
        base = ROOT / "adapter"
        if module in {"Reverse", "EndToEnd"}:
            # Legacy Lean imports are isolated from the module-only core package.
            (out / stem.with_suffix(".lean")).write_bytes(
                (base / stem.with_suffix(".lean.in")).read_bytes())
            base = out
        subprocess.run(lean + ["-DwarningAsError=true", "--root=" + str(base),
                               "-o", str(out / stem.with_suffix(".olean")),
                               str(base / stem.with_suffix(".lean"))],
                       env=env, check=True)
    # Check declarations against the public types, not just their axiom lists.
    audit = f"import NF130Bridge.{modules[-1]}\nopen OpenTuring.Theory.NF\n"
    for name, claim in targets.items():
        audit += f"example : {claim} := @{name}\n#print axioms {name}\n"
    result = subprocess.run(lean + ["-DwarningAsError=true", "--stdin"], input=audit,
                            env=env, text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    check_report(result.stdout, targets)


def check_report(report, targets):
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report)
    if [name for name, _ in rows] != list(targets):
        raise ValueError("missing, duplicate or unexpected proof audit result")
    for name, axioms in rows:
        if sorted(re.split(r",\s*", axioms)) != ["Classical.choice", "Quot.sound", "propext"]:
            raise ValueError(f"unexpected proof assumptions: {name}")


if __name__ == "__main__":
    main()
