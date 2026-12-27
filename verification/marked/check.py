"""Targeted reproduction check of the reviewed MS paper, before rebuilding."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DOCS = ROOT / "research/multiscale"
TEX = ROOT / "manuscripts"
DEP = DOCS / "DEPENDENCIES.md"
PDF = TEX / "multiscale.pdf"


def check_inputs():
    commit, *lines = (HERE / "github-a8d79da.txt").read_text().splitlines()
    assert commit == "a8d79daa6deddef71c213dc21c15c21997d53c88"
    for line in lines:
        digest, size, name = line.split("  ", 2)
        data = (ROOT / name).read_bytes()
        assert len(data) == int(size) and sha256(data).hexdigest() == digest, name
    print(f"{len(lines)} MS files agree with the recorded GitHub readback at {commit}.")
    deps = {}
    for line in DEP.read_text().splitlines():
        if line.startswith("| ") and not line.startswith("| ID"):
            _, node, prev, _, _, _ = map(str.strip, line.split("|"))
            needs = [] if prev == "—" else prev.split(", ")
            assert node not in deps and all(key in deps for key in needs), line
            deps[node] = needs
    todo = ["MS"]
    seen = set()
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(deps[k])
    assert len(deps) == 42 and set(deps) - seen == {"GIVEN"}
    print("MS reaches 41 of 42 ordered nodes. GIVEN is the additional supplied test.")
    for doc in [DEP, DOCS / "TARGET.md"]:
        for link in re.findall(r"\]\(([^)]+)\)", doc.read_text()):
            if "://" not in link:
                assert (doc.parent / link.split("#")[0]).is_file(), link
    print("Local file links in the statement of the target and dependencies resolve.")


def clean_build():
    import pymupdf
    with TemporaryDirectory() as d:
        work = Path(d)
        shutil.copy2(ROOT / "Makefile", work)
        (work / "manuscripts").mkdir()
        for f in ["multiscale.tex", "bridge.tex", "maximal.tex", "references.tex"]:
            shutil.copy2(TEX / f, work / "manuscripts")
        shutil.copytree(TEX / "ms", work / "manuscripts/ms")
        shutil.copytree(DOCS, work / "research/multiscale")
        other = Path("research/global-causality/GC-001-uniqueness.md")
        (work / other.parent).mkdir()
        shutil.copy2(ROOT / other, work / other)
        run = subprocess.run(["make", "multiscale"], cwd=work, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout[-3000:])
        for file in (TEX / "ms").glob("*.tex"):
            assert file.read_bytes() == (work / file.relative_to(ROOT)).read_bytes(), file
        log = (work / "build/multiscale.log").read_text()
        for word in ["LaTeX Warning:", "Overfull", "Underfull", "undefined", "LaTeX Error"]:
            assert word not in log, word
        with pymupdf.open(PDF) as paper, pymupdf.open(work / "build/multiscale.pdf") as built:
            assert len(paper) == len(built) == 200
            for a, b in zip(paper, built):
                assert a.get_text() == b.get_text(), a.number + 1
                assert a.get_pixmap().digest == b.get_pixmap().digest, a.number + 1
        print("Clean build matched generated TeX and the text and rendered images on all 200 pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="also compare a clean build with PyMuPDF")
    args = parser.parse_args()
    check_inputs()
    if args.build:
        clean_build()
