"""Eight-role register assembler; control blocks and postfix scripts share one trace."""
from dataclasses import dataclass

O, T, R, B, C, L, S, W = range(8)
HALT = 1976


@dataclass(frozen=True)
class Instruction:
    operation: str
    register: int
    targets: tuple[int, ...]


class Assembly:
    def __init__(self):
        self.code = {HALT: None}
        self.blocks = []
        self.covered = set()
        self.scripts = []

    def block(self, macro, *args):
        """Record only externally used macro calls, not their implementation steps."""
        before = set(self.code)
        macro(*args)
        self.blocks.append((macro.__name__, args))
        self.covered.update(self.code.keys() - before)

    @property
    def entries(self):
        return [script[0][0] for script in self.scripts]

    def emit(self, pc, operation, register, *targets):
        if pc in self.code:
            raise ValueError(f"Duplicate instruction {pc}")
        self.code[pc] = Instruction(operation, register, targets)

    def inc(self, pc, register, target):
        self.emit(pc, "+", register, target)

    def dec(self, pc, register, positive, zero):
        self.emit(pc, "-", register, positive, zero)

    def move(self, pc, source, target, continuation):
        self.dec(pc, source, pc + 1, continuation)
        self.inc(pc + 1, target, pc)

    def copy(self, pc, source, first, second, continuation):
        self.dec(pc, source, pc + 1, continuation)
        self.inc(pc + 1, first, pc + 2)
        self.inc(pc + 2, second, pc)

    def unpair(self, pc, register, continuation):
        self.dec(pc, register, pc + 1, pc + 6)
        self.dec(pc + 1, L, pc + 2, pc + 3)
        self.inc(pc + 2, O, pc)
        self.move(pc + 3, O, L, pc + 5)
        self.inc(pc + 5, L, pc)
        self.move(pc + 6, O, register, continuation)

    def field(self, pc, register, target, continuation):
        self.block(self.unpair, pc, register, pc + 8)
        self.block(self.move, pc + 8, L, target, continuation)

    def pair(self, pc, target, doubled, continuation):
        self.inc(pc, T, pc + 1)
        self.dec(pc + 1, L, pc + 2, pc + 3)
        self.inc(pc + 2, O, pc)
        self.move(pc + 3, T, L, pc + 5)
        self.dec(pc + 5, L, pc + 1, pc + 7)
        if doubled:
            self.copy(pc + 7, O, target, target, continuation)
        else:
            self.move(pc + 7, O, target, continuation)

    def push(self, pc, source, continuation):
        self.move(pc, S, L, pc + 2)
        self.pair(pc + 2, S, False, pc + 11 if source is not None else continuation)
        if source is not None:
            self.copy(pc + 11, source, L, T, pc + 14)
            self.move(pc + 14, L, source, continuation)

    def star(self, pc, continuation):
        self.unpair(pc, S, pc + 8)
        self.pair(pc + 8, T, True, continuation)


def assemble(words):
    a = Assembly()
    a.dec(0, S, 1, 2)
    a.inc(1, O, 3002)
    a.block(a.move, 3002, O, S, 8)
    a.dec(2, T, 2, 3)
    a.inc(3, T, 4)
    a.dec(4, C, 5, 10001)
    a.inc(5, W, 3)
    a.block(a.pair, 10001, S, False, 8)
    a.field(8, W, R, 18)
    a.field(18, W, B, 28)
    a.dec(28, R, 29, 1971)
    a.dec(29, R, 2000, 1909)
    a.dec(3000, R, 1800, 1909)
    a.inc(1800, C, 30000)
    pc = 30000
    for word in words:
        if not word:
            raise ValueError("An empty row is not a postfix program")
        script = []
        a.scripts.append(script)
        for symbol in word:
            if symbol in "ABCZ":
                successor = pc + (11 if symbol == "Z" else 16)
                a.push(pc, dict(A=R, B=B, C=C, Z=None)[symbol], successor)
            elif symbol == "*":
                successor = pc + 18
                a.star(pc, successor)
            elif symbol == "+":
                successor = pc + 1
                a.inc(pc, T, successor)
            else:
                raise ValueError(f"Unknown postfix symbol {symbol!r}")
            script.append((pc, symbol, successor))
            pc = successor
    if not a.scripts:
        raise ValueError("The rank loop needs at least one postfix row")
    # Only the last continuation jumps back to the rank loop.
    start, symbol, end = a.scripts[-1][-1]
    a.scripts[-1][-1] = (start, symbol, 3000)
    a.code = {p: Instruction(i.operation, i.register,
                            tuple(3000 if target == end else target for target in i.targets))
              if i else None for p, i in a.code.items()}
    a.block(a.push, 1909, B, 1925)
    a.block(a.star, 1925, 1944)
    a.dec(1943, T, 1944, 1951)
    a.dec(1944, C, 1943, 1946)
    a.dec(1946, B, 1947, 1948)
    a.inc(1947, T, 4000)
    a.inc(4000, T, 1946)
    a.dec(1948, T, 1944, 1951)
    a.dec(1949, C, 29, 1971)
    # Both sites of this comparison move are consumed separately.
    a.move(1951, B, T, 1949)
    a.block(a.push, 2000, None, 2011)
    a.block(a.push, 2011, C, 2027)
    a.block(a.star, 2027, 2045)
    a.inc(2045, T, 1800)
    a.dec(1971, C, 1972, 1977)
    a.dec(1972, C, 1973, 1977)
    a.dec(1973, C, 1977, HALT)
    a.dec(1977, C, 1977, 1978)
    a.block(a.unpair, 1978, S, 1986)
    a.block(a.move, 1986, L, C, 0)
    if any(t not in a.code for i in a.code.values() if i for t in i.targets):
        raise ValueError("Dangling program edge")
    return a
