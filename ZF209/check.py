"""Run the standalone ZF209 preflight with fixed, independent expectations."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
from zf_preflight import Machine, main

MACHINE = Machine(
    label="ZF209",
    table="data/zf209.tm",
    sha256="6b8acf3cf8523e2c2db2020f69c19f7ced2b1343e1b09621697515ed54b6eabd",
    rows=418,
    theorem="PalomarZF209.exact209Claim",
)

if __name__ == "__main__":
    main(ROOT, MACHINE)
