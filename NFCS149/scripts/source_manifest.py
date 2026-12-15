#!/usr/bin/env python3
"""Record or verify the standalone source snapshot, independently of build receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
INVENTORY = Path("NFCS149/docs/validation/proof-sources.json")
MANIFEST = Path("NFCS149/docs/source-manifest.sha256")
PROOF_ROOTS = (".github/tests/", "NFCS149/formalization/", "OpenTuring/", "Vendor/")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventories():
    # Use the actual portable bundle, not Git's index. This also works in a
    # standalone export or ZIP and includes new files before their first commit.
    with tempfile.TemporaryDirectory() as work:
        bundle = Path(work) / "snapshot"
        subprocess.run(["bash", str(ROOT / "NFCS149/scripts/export.sh"), str(bundle)], check=True)
        hashes = {path.relative_to(bundle).as_posix(): digest(path.read_bytes())
                  for path in sorted(bundle.rglob("*")) if path.is_file()
                  and path.relative_to(bundle) not in (INVENTORY, MANIFEST)}
    proofs = {name: hashes.pop(name) for name in sorted(hashes)
              if name.startswith(PROOF_ROOTS) and name.endswith(".lean")}
    inventory = (json.dumps(proofs, indent=2, sort_keys=True) + "\n").encode()
    # Hash the proof index, not a second copy of all its entries.
    hashes[INVENTORY.as_posix()] = digest(inventory)
    manifest = ("# Standalone NFCS149 export, relative to its root. Excludes this file.\n"
                "# Proof sources are indexed by docs/validation/proof-sources.json under NFCS149.\n"
                + "".join(f"{sha}  {name}\n" for name, sha in sorted(hashes.items())))
    return {INVENTORY: inventory, MANIFEST: manifest.encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh both indexes for a release")
    args = parser.parse_args()
    for name, data in inventories().items():
        path = ROOT / name
        if args.write:
            path.write_bytes(data)
        elif not path.is_file() or path.read_bytes() != data:
            raise SystemExit(f"Stale source inventory: {name}. Review changes before using --write.")
    print("Standalone source indexes " + ("written." if args.write else "verified."))


if __name__ == "__main__":
    main()
