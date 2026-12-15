#!/usr/bin/env python3
"""Check the pinned NFCS149 source and generate the native and packed tables."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "OpenTuring/scripts"))
from postfix_machine.source import Machine, main

MACHINE = Machine(
    root=ROOT, name="NFCS149", states=149, filename="nfcs149.tm",
    table_digest="7afa089bd07341cd3d8506fe00093bca898ceb6babf85b9065188a81e079a3d9",
    row_digest="7eb98008de3f0a69b8e68d40fe311fb2639fe2fe0f05abe364d90307ff2443a9",
    halt_from=44,
)

if __name__ == "__main__":
    main(MACHINE)
