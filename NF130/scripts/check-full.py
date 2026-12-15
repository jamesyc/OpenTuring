#!/usr/bin/env python3
"""Check the NF130 core and the full, two-way pure NF equivalence."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from interpretation import OUTER, ROOT, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="path to the pinned Pure_NF_130.zip")
    archive = parser.parse_args().archive.resolve()
    # Fail before starting Lake. The port checks both hashes again at point of use.
    try:
        checked(archive.read_bytes(), OUTER).close()
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    subprocess.run(["bash", "scripts/check-partial.sh", "--lean"], cwd=ROOT, env=env, check=True)
    with TemporaryDirectory(prefix="nf130-") as tmp:
        subprocess.run(["lake", "env", sys.executable, "-B", "../scripts/interpretation.py",
                        archive, "--out", Path(tmp) / "proof"],
                       cwd=ROOT / "formalization", env=env, check=True)
    print("NF130: both directions and endpoint audits passed.")


if __name__ == "__main__":
    main()
