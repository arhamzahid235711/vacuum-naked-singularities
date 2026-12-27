"""Record or check the indexed Git tree. Excludes the generated index itself."""
import argparse
import hashlib
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
out = "verification/files.sha256"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--record", action="store_true", help="index staged files before committing")
args = parser.parse_args()
def git(*a):
    return subprocess.check_output(["git", *a], cwd=root)
lines = []
cache = {}
size = 0
for item in git("ls-files", "--stage", "-z").split(b"\x00"):
    if not item:
        continue
    obj, path = item.decode().split("\t", 1)
    mode, ref, stage = obj.split()
    if path == out:
        continue
    if mode not in ("100644", "100755") or stage != "0" or "\n" in path:
        raise ValueError((path, mode, stage))
    if ref not in cache:
        b = git("cat-file", "blob", ref)
        cache[ref] = (hashlib.sha256(b).hexdigest(), len(b))
    digest, n = cache[ref]
    size += n
    lines.append(f"{digest}  {path}\n")
table = "".join(lines)
if args.record:
    (root / out).write_text(table, encoding="utf-8")
elif (root / out).read_text(encoding="utf-8") != table:
    raise ValueError("Indexed files differ from verification/files.sha256")
print(f"{len(lines)} files, {len(cache)} different objects, {size} bytes, excluding {out}")

