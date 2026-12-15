"""Cross-check the physical table, its quotient, the startup and the ordered decoder sites."""
import hashlib
import re
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
MACHINE = PACKAGE / "formalization/Berkeley_279/Machine"
FINAL_SHA256 = "f9e2d777fe666c461d6369bba1c3ef53b0ba14fcbe48980e24982f75314dc8f2"


def read_table(path: Path, count: int) -> list[int]:
    lines = path.read_text().splitlines()
    if len(lines) != count:
        raise ValueError(f"{path}: expected {count} state rows, found {len(lines)}")
    rows = []
    for line in lines:
        tokens = line.split()
        if len(tokens) != 2:
            raise ValueError(f"{path}: each state row must have two actions: {line!r}")
        for read, token in enumerate(tokens):
            if token == "---":
                # The explicit .named.tm convention: preserve read, move R,
                # then enter the separate halt state.
                rows.append(4 * count + 2 * read + 1)
            else:
                match = re.fullmatch(r"([01])([LR])(\d+)", token)
                if match is None:
                    raise ValueError(f"{path}: invalid action {token!r}")
                write, direction, target = match.groups()
                if int(target) >= count:
                    raise ValueError(f"{path}: working-state target {target} exceeds the table")
                rows.append(4 * int(target) + 2 * int(write) + int(direction == "R"))
    return rows


def packed(rows: list[int]) -> int:
    if not all(0 <= value < 2048 for value in rows):
        raise ValueError("Action cannot be represented in 11 bits")
    return sum(value << (11 * index) for index, value in enumerate(rows))


def run(rows: list[int], steps: int) -> tuple[int, int, int]:
    state = left = right = 0
    for _ in range(steps):
        if state >= len(rows) // 2:
            raise ValueError("Machine halted before the expected startup step")
        row = rows[2 * state + right % 2]
        state, written, tail = row // 4, row // 2 % 2, right // 2
        if row % 2:
            left, right = 2 * left + written, tail
        else:
            left, right = left // 2, 4 * tail + 2 * written + left % 2
    return state, left, right


def natural_array(source: str, name: str) -> list[int]:
    body = re.search(rf"def {name} : Array Nat := #\[([\d\s,]+)\]", source)
    if not body:
        raise ValueError(f"Missing Lean array {name}")
    return [int(value.strip()) for value in body[1].split(",")]


def numeral(source: str, name: str) -> int:
    result = re.search(rf"^def {name} : Nat := (0x[\da-fA-F]+)$", source, re.M)
    if not result:
        raise ValueError(f"Missing Lean packed numeral {name}")
    return int(result[1], 16)


def check_table() -> None:
    table = PACKAGE / "data/berkeley-279.tm"
    if hashlib.sha256(table.read_bytes()).hexdigest() != FINAL_SHA256:
        raise ValueError("Frozen B279 table SHA-256 mismatch")
    rows = read_table(table, 279)
    literal = (MACHINE / "Literal.lean").read_text()
    if rows != natural_array(literal, "literal"):
        raise ValueError("Lean literal rows differ from the physical table")
    if packed(rows) != numeral(literal, "packedLiteral"):
        raise ValueError("Lean packed literal differs from the physical table")
    if run(rows, 72604) != (
        141, 0x15D554FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF, 0xFC
    ):
        raise ValueError("B279 startup replay reached the wrong configuration")

    source = (MACHINE / "QuotientData.lean").read_text()
    original = natural_array(source, "prequotientLiteral")
    classes = natural_array(source, "quotientClasses")
    if not (len(original) == 564 and len(classes) == 282):
        raise ValueError("B279 prequotient table or class count is incorrect")
    if not (classes[0] == 0 and set(classes) == set(range(279))):
        raise ValueError("B279 quotient does not preserve the initial state or cover the working states")
    if packed(original) != numeral(source, "prequotientPacked"):
        raise ValueError("Lean packed prequotient differs from its rows")
    for i, action in enumerate(original):
        target, flags = divmod(action, 4)
        if target > 282:
            raise ValueError(f"Prequotient action {i} has an invalid target: {target}")
        target = 279 if target == 282 else classes[target]
        if 4 * target + flags != rows[2 * classes[i // 2] + i % 2]:
            raise ValueError(f"Prequotient action {i} does not map to its literal action")
    mirror = (MACHINE / "MirrorData.lean").read_text()
    if packed([action ^ 1 for action in original]) != numeral(mirror, "mirrorBits"):
        raise ValueError("Mirrored actions differ from the Lean mirror numeral")


def check_decoder() -> None:
    source = (MACHINE / "DecoderData.lean").read_text()
    nodes = dict(re.findall(r"^def node(\d+) : ProgramTree 9 := (.+)$", source, re.M))
    root = re.search(r"def graph : ProgramTree 9 := node(\d+)", source)
    if not (len(nodes) == 285 and root):
        raise ValueError("Decoder definitions or root are missing")
    flags = numeral(source, "nativeSites")
    digest = hashlib.sha256()
    count = 0

    def visit(node: str, path: str) -> None:
        nonlocal count
        start = count
        branch = re.fullmatch(r"\.node (\d+) node(\d+) node(\d+)", nodes[node])
        if branch:
            size, left, right = branch.groups()
            if max(int(left), int(right)) >= int(node):
                raise ValueError(f"Decoder node {node} points forward or has a cycle")
            visit(left, path + "0")
            visit(right, path + "1")
            if count - start != int(size):
                raise ValueError(f"Decoder node {node} does not cover its declared site count")
        else:
            leaf = re.fullmatch(r"\.leaf \(?\.(\w+)(.*?)\)?", nodes[node])
            if not leaf:
                raise ValueError(f"Invalid decoder leaf {node}: {nodes[node]}")
            fields = [path, leaf[1], *re.findall(r"\d+", leaf[2]), str((flags >> count) & 1)]
            digest.update((" ".join(fields) + "\n").encode())
            count += 1

    visit(root[1], "")
    if not (count == 7332 and flags >> count == 0):
        raise ValueError("Decoder site or flag count differs from the reference")
    # The reference enumerates (path, instruction, operands, bypass bit) in native program order.
    if digest.hexdigest() != "4401be6787ae3f1dba8caab2c63e898458d112928c7abdf6e6faa3d3d8a5d29d":
        raise ValueError("Ordered decoder-site digest differs from the reference")


if __name__ == "__main__":
    check_table()
    check_decoder()
    print("Verified 558 literal actions, the 282-to-279 quotient, 72,604 startup steps and 7,332 decoder sites.")
