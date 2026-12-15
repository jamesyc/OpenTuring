"""Reconstruct the frozen internal-arithmetic section from its live sources.

The published challenges put Succ between Empty and Pair. The basic relations
now live in a separate module, but the published layout and its section label
are unchanged. This emitter never reads the challenge or a frozen declaration
body.
"""
import re

SCOPE = re.compile(r"(?ms)^section InternalSets\n(.*?)^end InternalSets$")
DOC = re.compile(r"(?m)^/-- ")
DEFINITION = re.compile(r"(?m)^def (\w+)\b")

PLACEMENT = {
    "Succ": ("Empty",),
    "Inductive": ("Pair", "OrderedPair", "At", "FunctionOn"),
}


def _blocks(text, path):
    scopes = list(SCOPE.finditer(text))
    if len(scopes) != 1:
        raise ValueError(f"{path}: expected one InternalSets section")
    scope = scopes[0]
    body = scope[1]
    start_positions = [doc.start() for doc in DOC.finditer(body)] + [len(body)]
    blocks = {}
    for start, end in zip(start_positions, start_positions[1:]):
        block = body[start:end]
        names = DEFINITION.findall(block)
        if len(names) != 1 or names[0] in blocks:
            raise ValueError(f"{path}: expected one new documented definition per block: {names}")
        blocks[names[0]] = scope.start(1) + start, block.rstrip("\n")
    return blocks


def frozen_internal_source(library):
    """Emit the legacy section, using bodies from the canonical Lean files."""
    internal = library / "SetTheory/Arithmetic/Internal.lean"
    relations = library / "SetTheory/Membership/Relations.lean"
    text = internal.read_text()
    old = _blocks(text, internal)
    current = _blocks(relations.read_text(), relations)
    insertions = []
    for anchor, names in PLACEMENT.items():
        if anchor not in old:
            raise ValueError(f"{internal}: missing frozen insertion point {anchor}")
        for name in names:
            if name in old or name not in current:
                raise ValueError(f"{name} must occur only in {relations}")
        insertions.append((old[anchor][0], "".join(current[name][1] + "\n" for name in names)))
    for pos, source in sorted(insertions, reverse=True):
        text = text[:pos] + source + text[pos:]
    return text
