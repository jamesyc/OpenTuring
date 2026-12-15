"""Run the standalone ZF207 preflight with fixed, independent expectations."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
from zf_preflight import Machine, main

MACHINE = Machine(
    label="ZF207",
    table="data/zf207.tm",
    sha256="e8bbb3d03034a24b27d1255533910581e981b1cdda63e11696ee06b02a18e9b2",
    rows=414,
    theorem="PalomarZF207.exact207Claim",
)

if __name__ == "__main__":
    main(ROOT, MACHINE)
