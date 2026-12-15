#!/usr/bin/env python3
"""Check the pinned NF130 source and generate the native and packed tables."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "OpenTuring/scripts"))
from postfix_machine.source import Machine, main

MACHINE = Machine(
    root=ROOT, name="NF130", states=130, filename="nf130.tm",
    table_digest="e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584",
    row_digest="75fefe1bc6d0d99014a0887f504300148beb0928078a83d5ce944d951fb3e2f6",
    halt_from=44,
)

if __name__ == "__main__":
    main(MACHINE)
