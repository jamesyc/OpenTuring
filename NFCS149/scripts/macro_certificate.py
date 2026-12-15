#!/usr/bin/env python3
"""Check the NFCS149 non-row macros and literal row scripts."""
from machine_data import MACHINE
from postfix_machine.macros import main

if __name__ == "__main__":
    main(MACHINE)
