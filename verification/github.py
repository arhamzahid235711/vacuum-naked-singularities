"""Read-only GitHub verification of a full research checkpoint.

Given an expected commit, compare both branch heads, all checkpoint tags,
the entire recursive API tree and, optionally, selected GitHub file payloads.
Requires git and gh. No remote writes are made.
"""
from pathlib import Path
import argparse
import base64
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parents[1]
repository = "arhamzahid235711/vacuum-naked-singularities"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--expected", default="HEAD")
parser.add_argument("--contents", action="store_true", help="compare selected file payloads too")
args = parser.parse_args()

def cmd(*a):
    return subprocess.check_output(a, cwd=root)

def api(path):
    return json.loads(cmd("gh", "api", "repos/" + repository + path))

def require(condition, msg):
    if not condition:
        raise SystemExit("Mismatch: " + msg)

rev = cmd("git", "rev-parse", "--verify", args.expected + "^{commit}").decode().strip()
repo = api("")
require(repo["full_name"] == repository, "repository")
print(repo["html_url"], repo["visibility"], repo["default_branch"])
require(repo["default_branch"] == "main", "default branch")
for branch in ("main", "research/vacuum-instability"):
    head = api("/git/ref/heads/" + branch)["object"]["sha"]
    print(branch, head)
    require(head == rev, branch)
commit = api("/commits/main")
require(commit["sha"] == rev, "main on commits API")
print(commit["html_url"])
tree = api("/git/trees/" + rev + "?recursive=1")
require(not tree["truncated"], "partial tree")
payload = {entry["path"]: (entry["mode"], entry["sha"], entry["size"])
           for entry in tree["tree"] if entry["type"] == "blob"}
want = {}
for raw in cmd("git", "ls-tree", "-r", "-l", "-z", rev).split(b"\0"):
    if not raw:
        continue
    meta, name = raw.decode().split("\t", 1)
    mode, kind, sha, size = meta.split()
    require(kind == "blob", name)
    want[name] = (mode, sha, int(size))
require(payload == want, "tree objects, modes or sizes")
print("GitHub tree verified", len(want), "files")
targets = {}
for entry in cmd("git", "ls-remote", "--tags", "https://github.com/" + repository + ".git").decode().splitlines():
    obj, ref = entry.split()
    if ref.startswith("refs/tags/checkpoint/") and ref.endswith("^{}"):
        targets[ref.split("/")[-1][:-3]] = obj
for h in cmd("git", "rev-list", "--reverse", rev).decode().splitlines():
    tag = h[:7]
    require(targets.get(tag) == h, "annotated checkpoint/" + tag)
    print("checkpoint/" + tag, h)
if args.contents:
    inspect = {p for p in want if p.startswith(("manuscripts/ms/", "formalization/"))}
    inspect.update(("manuscripts/multiscale.tex", "manuscripts/multiscale.pdf",
        "manuscripts/bridge.pdf", "archive/delivery/baseline-4453d31.pdf",
        "audit/4453d31/referee3-4453d31.pdf", "audit/4453d31/coverage.tsv",
        "audit/multiscale/71449ec/00-verdict.md", "audit/multiscale/1e077bc/addendum-1e077bc.md",
        "audit/multiscale/UE-010-integrated-audit.md", "audit/multiscale/GC-021-integrated-review.md",
        "audit/referee1.md", "audit/referee2.md", "audit/referee3.md",
        "research/multiscale/MS-theorem.md", "research/multiscale/DEPENDENCIES.md",
        "audit/multiscale/GC-023/independent.md", "research/multiscale/MS-6-damping.md",
        "verification/1e077bc/local/lean-ms.log", "README.md", "MANIFEST.md", "verification/files.sha256"))
    for path in sorted(inspect):
        blob = api("/git/blobs/" + payload[path][1])
        require(blob["encoding"] == "base64", "blob encoding")
        data = base64.b64decode(blob["content"])
        require(data == cmd("git", "show", rev + ":" + path), path)
        print(hashlib.sha256(data).hexdigest(), path)
    print("GitHub payloads verified", len(inspect))
