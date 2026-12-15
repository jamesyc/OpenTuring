#!/usr/bin/env python3
"""Independently replay the NF130 finite startup checkpoint."""
from machine_data import MACHINE
from postfix_machine.replay import main

if __name__ == "__main__":
    main(MACHINE, steps=432108)
