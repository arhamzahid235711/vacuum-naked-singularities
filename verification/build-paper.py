#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compile the working paper from its source-only archive with pdfLaTeX."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "paper"
OUT = ROOT / "build" / "paper"
PDF = SOURCE / "main.pdf"
ARCHIVE = OUT / "source.zip"
STAMP = (2026, 12, 27, 0, 0, 0)
EPOCH = "1798329600"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_archive():
    files = [SOURCE / "main.tex", *sorted((SOURCE / "sections").glob("*.tex"))]
    with ZipFile(ARCHIVE, "w") as archive:
        for path in files:
            if path.is_symlink():
                raise SystemExit(f"Unexpected source link {path}")
            name = path.relative_to(SOURCE).as_posix()
            member = ZipInfo(name, date_time=STAMP)
            member.external_attr = 0o100644 << 16
            archive.writestr(member, path.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(ARCHIVE) as archive:
        size = ARCHIVE.stat().st_size
        extracted = sum(member.file_size for member in archive.infolist())
        if size > 100 * 2**20 or size + extracted > 250 * 2**20:
            raise SystemExit("Source exceeds the deposit size limits.")
        print(f"{len(files)} TeX files, {size} bytes zipped, {extracted} unpacked")
        print(f"{digest(ARCHIVE)}  source.zip")
    return {path.relative_to(SOURCE).as_posix() for path in files}


def check_references(directory):
    aux = (directory / "main.aux").read_text()
    references = set(re.findall(r"\\bibcite\{([^{}]+)\}", aux))
    cites = {
        key.strip() for citation in re.findall(r"\\citation\{([^{}]+)\}", aux)
        for key in citation.split(",")
    }
    if not references or references != cites:
        raise SystemExit(f"Unknown citations {cites - references}, unused entries {references - cites}")
    labels = re.findall(r"\\newlabel\{([^{}]+)\}", aux)
    if not labels or len(labels) != len(set(labels)):
        raise SystemExit("Missing or duplicate labels")
    print(f"{len(labels)} labels, {len(references)} cited bibliography entries")


def compile_archive(directory, names):
    with ZipFile(ARCHIVE) as archive:
        archive.extractall(directory)
    env = dict(os.environ, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1", TZ="UTC")
    cmd = ["pdflatex", "-no-shell-escape", "-recorder", "-halt-on-error",
           "-file-line-error", "-interaction=nonstopmode", "main.tex"]
    print(subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[0])
    last = None
    for i in range(1, 6):
        path = OUT / f"pass{i}.txt"
        with path.open("wb") as stream:
            status = subprocess.run(cmd, cwd=directory, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, check=False)
        if status.returncode != 0:
            raise SystemExit(path.read_text(errors="replace")[-2500:])
        current = tuple((directory / f"main.{ext}").read_bytes() for ext in ("aux", "toc", "out")
                        if (directory / f"main.{ext}").exists())
        if i >= 3 and current == last:
            break
        last = current
    else:
        raise SystemExit("References did not stabilize in five passes.")
    log = (directory / "main.log").read_text(errors="replace")
    errors = [line for line in log.splitlines()
              if re.search(r"Warning:|Overfull |Underfull |^! |Missing character:", line)]
    if errors:
        raise SystemExit("\n".join(errors))
    index = (directory / "main.fls").read_text()
    for name in names:
        if f"INPUT ./{name}\n" not in index and f"INPUT {name}\n" not in index:
            raise SystemExit(f"Unreferenced source {name}")
    check_references(directory)
    shutil.copyfile(directory / "main.aux", OUT / "main.aux")
    built = directory / "main.pdf"
    shutil.copyfile(built, OUT / "main.pdf")
    print(next(line for line in log.splitlines() if "Output written on" in line))
    print(f"{digest(built)}  main.pdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="refresh paper/main.pdf")
    mode.add_argument("--check", action="store_true", help="require an identical committed PDF")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    names = source_archive()
    with tempfile.TemporaryDirectory() as working:
        compile_archive(Path(working), names)
    if args.write:
        shutil.copyfile(OUT / "main.pdf", PDF)
    if args.check:
        if not PDF.exists() or digest(OUT / "main.pdf") != digest(PDF):
            raise SystemExit("The PDF differs. Check the source and pdfLaTeX distribution.")
        print("Reproduced the committed PDF byte for byte.")


if __name__ == "__main__":
    main()
