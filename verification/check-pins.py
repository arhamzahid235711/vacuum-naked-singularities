#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the installed Lean distribution and each resolved external dependency."""

import json
from pathlib import Path
import re
import subprocess
import sys

PROJECT = Path(__file__).resolve().parents[1] / "formalization"


def output(path, *cmd):
    return subprocess.check_output(cmd, cwd=path, encoding="utf-8").strip()


def require(test, message):
    if not test:
        raise SystemExit(message)


def check(project):
    pin = (project / "lean-toolchain").read_text().strip()
    match = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", pin)
    require(match, f"Unexpected toolchain pin {pin!r}")
    version = output(project, "lean", "--version")
    require(version.startswith(f"Lean (version {match[1]},"), f"Toolchain mismatch {version!r}")
    print(version)

    manifest = json.loads((project / "lake-manifest.json").read_text())
    directory = project / manifest["packagesDir"]
    names = set()
    for package in manifest["packages"]:
        name = package["name"]
        require(package["type"] == "git" and name not in names,
                f"Expected a single pinned Git dependency for {name}")
        names.add(name)
        path = directory / name
        require(path.is_dir(), f"Missing {name}. Run lake exe cache get in {project}")
        require(Path(output(path, "git", "rev-parse", "--show-toplevel")).resolve() == path.resolve(),
                f"{name} is not its own checkout")
        sha = output(path, "git", "rev-parse", "HEAD")
        require(sha == package["rev"] and re.fullmatch(r"[0-9a-f]{40}", sha),
                f"Revision mismatch for {name}, found {sha}")
        require(not output(path, "git", "status", "--porcelain"),
                f"Unexpected changes in {name}")
        print(f"{name} {sha}")
    require({"mathlib", "SpernerBrouwer"} <= names, "Missing a required package")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run verification/check-pins.py without arguments")
    check(PROJECT)
