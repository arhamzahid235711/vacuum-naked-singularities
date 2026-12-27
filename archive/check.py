"""Check and optionally reconstitute the research files captured in workspace.tsv.

Requires the complete Git history. The optional output directory must be new.
Excluded third-party material and build intermediates are not reconstructed.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--restore", type=Path, help="new directory for exact byte copies")
args = parser.parse_args()
if args.restore:
    args.restore.mkdir(parents=True, exist_ok=False)
seen = set()
hashes = set()
with (root / "archive/workspace.tsv").open(encoding="utf-8") as file:
    for row in csv.DictReader(file, delimiter="\t"):
        location = row["location"]
        name = row["original"]
        if name in seen or Path(name).is_absolute() or ".." in Path(name).parts:
            raise ValueError(name)
        if re.match(r"^[a-f0-9]{40}:", location):
            data = subprocess.check_output(["git", "show", location], cwd=root)
        else:
            path = (root / location).resolve()
            if not path.is_relative_to(root):
                raise ValueError(location)
            data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        if digest != row["sha256"] or len(data) != int(row["bytes"]):
            raise ValueError((name, location))
        seen.add(name)
        hashes.add(digest)
        if args.restore:
            dest = args.restore / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(data)
print(f"{len(seen)} file records checked, {len(hashes)} distinct SHA-256 values")

