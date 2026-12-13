#!/usr/bin/env python3
"""Generate the bounded parallel schedule for the kernel decoder audit."""

import argparse
from pathlib import Path


MACHINE = Path(__file__).resolve().parents[1] / "formalization/Berkeley_279/Machine"
NAMESPACE = "Berkeley_279.Native.Decoder"
MODULE = "Berkeley_279.Machine.Ranges"
SITES = 7332
BLOCK_SIZE = 230
LANES = 4
KERNEL_CHUNK = 16
KERNEL_CHUNK_BY_BLOCK = {18: 4, 20: 4}


def proof_sources() -> dict[Path, str]:
    sources = {}
    lows = list(range(0, SITES, BLOCK_SIZE))
    blocks = [f"Block{i:02}" for i in range(len(lows))]
    names = [f"decoderBlock{i:02}" for i in range(len(lows))]
    for i, low in enumerate(lows):
        high = min(low + BLOCK_SIZE, SITES)
        chunk = KERNEL_CHUNK_BY_BLOCK.get(i, KERNEL_CHUNK)
        dependency = "Verify" if i < LANES else blocks[i - LANES]
        sources[MACHINE / "Ranges" / f"{blocks[i]}.lean"] = f"""module
public import {MODULE}.{dependency}
public section
verify_decoder_interval {names[i]} {low} {high} {chunk}
"""

    imports = "\n".join(f"public import {MODULE}.{block}" for block in blocks[-LANES:])
    proof_rows = ",\n".join("    " + ", ".join(names[i:i + 4]) for i in range(0, len(names), 4))
    sources[MACHINE / "DecoderCertified.lean"] = f"""module
{imports}
public section

namespace {NAMESPACE}

/-- The partition is consecutive and covers every decoder site. -/
theorem all_decoder_sites : OpenTuring.Verification.Interval siteCheck 0 {SITES} :=
  join_intervals [
{proof_rows}]

/-- Every concrete instruction, including each zero and positive decrement
branch, has its symbolic physical execution certificate. -/
theorem every_site (i : Nat) (bound : i < count) :
    verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)) :=
  siteCheck_sound (all_decoder_sites i (Nat.zero_le _) bound)

end {NAMESPACE}
"""
    return sources


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for path, source in proof_sources().items():
        if path.is_file() and path.read_text() == source:
            continue
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
        else:
            raise SystemExit(f"Decoder range proof differs: {path.name}")


if __name__ == "__main__":
    main()
