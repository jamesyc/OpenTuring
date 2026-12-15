"""Source dependency graph used by architecture and clean-consumer checks.

This describes imports, not Lean elaboration or theorem correctness. Lean builds
remain the authority for type checking.
"""
from pathlib import Path
import re

# Tokenize escaped components before joining their hierarchical name.
_ID_PART = r"(?:«[^»]+»|(?:[^\W\d]|_)[\w'!?₀-₉]*)"
_MODULE_ID = re.compile(rf"{_ID_PART}(?:\.{_ID_PART})*")
_COMPONENT = re.compile(_ID_PART)
_SPACE = re.compile(r"\s*")
_KEYWORDS = {word: re.compile(rf"{word}(?![\w'.!?])")
             for word in ("module", "prelude", "public", "private", "meta", "import", "all")}


def header_space(source: str, pos: int, *, docs=False) -> int:
    """Skip whitespace and nested comments; docs end an import header."""
    while True:
        pos = _SPACE.match(source, pos).end()
        if source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = len(source) if end < 0 else end
        elif source.startswith("/-", pos) and (docs or not source.startswith(("/--", "/-!"), pos)):
            depth, pos = 1, pos + 2
            while pos < len(source) and depth:
                if source.startswith("/-", pos):
                    depth, pos = depth + 1, pos + 2
                elif source.startswith("-/", pos):
                    depth, pos = depth - 1, pos + 2
                else:
                    pos += 1
            if depth:
                raise ValueError("unterminated Lean block comment in header")
        else:
            return pos


def module_name(name: str) -> str:
    parts = [part.removeprefix("«").removesuffix("»")
             for part in _COMPONENT.findall(name)]
    if any("." in part or "/" in part or "\\" in part for part in parts):
        raise ValueError(f"Unsupported escaped import component in {name}")
    return ".".join(parts)


# A command may follow a modifier and span multiple lines. Skip quoted text
# and nested comments instead of treating documentation as assertions.
_LITERAL = re.compile(r"""r(#*)".*?"\1|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'""", re.S)


def negative_imports(source: str):
    """Yield module names in assert_not_imported commands in project sources."""
    if "assert_not_imported" not in source:
        return
    pos, reading = 0, False
    while (pos := header_space(source, pos, docs=True)) < len(source):
        if literal := _LITERAL.match(source, pos):
            pos, reading = literal.end(), False
        elif token := _MODULE_ID.match(source, pos):
            pos = token.end()
            name = token.group()
            if name == "assert_not_imported":
                reading = True
            elif reading and (name[0].isupper() or name.startswith("«")):
                yield module_name(name)
            else:
                reading = False
        else:
            pos, reading = pos + 1, False


def forbidden_packages(source, reachable):
    """Bare provider bans cover submodules; named module assertions stay exact in Lean."""
    banned = {"Foundation", "Mathlib"}.intersection(negative_imports(source))
    return sorted(name for name in reachable if name.partition(".")[0] in banned)


def import_entries(source: str) -> list[tuple[str, bool]]:
    """Read contiguous header imports or reject an unrecognized module path."""
    def keyword(word, pos):
        match = _KEYWORDS[word].match(source, pos)
        if match:
            return header_space(source, match.end())
        return pos

    pos = keyword("prelude", keyword("module", header_space(source, int(source.startswith("\ufeff")))))
    result = []
    while True:
        modifiers = pos
        while True:
            end = keyword("meta", keyword("private", keyword("public", modifiers)))
            if end == modifiers:
                break
            modifiers = end
        pos = keyword("import", modifiers)
        if pos == modifiers:
            return result
        module_start = keyword("all", pos)
        module = _MODULE_ID.match(source, module_start)
        if module is None:
            raise ValueError(f"Unsupported Lean import at line {source.count(chr(10), 0, module_start) + 1}")
        end = header_space(source, module.end())
        if end == module.end() and end < len(source) and not source.startswith(("/--", "/-!"), end):
            raise ValueError(f"Unsupported Lean import at line {source.count(chr(10), 0, end) + 1}")
        result.append((module_name(module.group()), module_start != pos))
        pos = end


def imports(source: str) -> list[str]:
    return [name for name, _ in import_entries(source)]


def modules(root: Path):
    return {".".join(p.relative_to(root).with_suffix("").parts): p
            for p in (root / "OpenTuring").rglob("*.lean")}


def graph(root: Path):
    return {name: set(imports(path.read_text()))
            for name, path in modules(root).items()}


def closure(edges, roots):
    pending, result = list(roots), set()
    while pending:
        name = pending.pop()
        if name in result:
            continue
        result.add(name)
        pending.extend(edges.get(name, ()))
    return result


def build_times(lines):
    """Lake's per-module wall times. A cache replay is not a timed build."""
    times = {}
    pattern = re.compile(r"\] Built (OpenTuring\.\S+) \(([\d.]+)(ms|s)\)")
    for line in lines:
        if match := pattern.search(line):
            name, value, unit = match.groups()
            times[name] = float(value) / (1000 if unit == "ms" else 1)
    return times


def component_report(edges, times, roots):
    """Measure source closures and the observed part of each build."""
    reverse = {name: set() for name in edges}
    for name, deps in edges.items():
        for dep in deps & edges.keys():
            reverse[dep].add(name)
    rows = ["### OpenTuring component imports", "",
            "Module | Components | Other dependents | External roots | Timed builds | Sum of times",
            "--- | ---: | ---: | --- | ---: | ---:"]
    for root in roots:
        if root not in edges:
            raise ValueError(f"Unknown component {root}")
        reachable = closure(edges, [root])
        components = reachable & edges.keys()
        dependents = len(closure(reverse, [root])) - 1
        external = sorted({m.partition('.')[0] for m in reachable - components})
        measured = components & times.keys()
        duration = f"{sum(times[m] for m in measured):.2f}s" if measured else "—"
        rows.append(f"`{root}` | {len(components)} | {dependents} | {', '.join(external) or '—'} "
                    f"| {len(measured)} | {duration}")
    rows += ["", "Counts include the imported component. External roots come from explicit imports. "
             "Times sum Lake's reported module durations in each closure. Parallel jobs overlap, "
             "and reused artifacts have no timing.", ""]
    return "\n".join(rows)
