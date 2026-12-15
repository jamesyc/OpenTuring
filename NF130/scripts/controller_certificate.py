#!/usr/bin/env python3
"""Replay the controller against the six literal NF130 rows."""
from machine_data import MACHINE
from postfix_machine.controller import main

EXPECTED = dict(instructions=1645, issue_words=1645, phases=2420, segments=2444,
                forced_zero=24, longest=333,
                row_entries=[30000, 30588, 30775, 30918, 31135, 31415])

if __name__ == "__main__":
    main(MACHINE, EXPECTED, "six")
