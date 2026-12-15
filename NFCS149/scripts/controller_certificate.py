#!/usr/bin/env python3
"""Replay the controller against the seven literal NFCS149 rows."""
from machine_data import MACHINE
from postfix_machine.controller import main

EXPECTED = dict(instructions=2176, issue_words=2176, phases=3199, segments=3230,
                forced_zero=31, longest=333,
                row_entries=[30000, 30143, 30360, 30812, 30999, 31279, 31467])

if __name__ == "__main__":
    main(MACHINE, EXPECTED, "seven")
