# Review of the revised assembly

The [report](referee.md) is a signed internal AI assessment of [f97a898](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/f97a8982c2f4b06cec520f8b6fd9eb58e891e61d). It examines the changes from [0bca917](../0bca917/referee.md) and their downstream use, incorporating earlier assessments of the unchanged components. It checks the individual GC-023 bounds on both constructions, the full lapse-renormalized range and the joint curvature divergence. The last section records the limits of the verdict and a clarification concerning the entire rough cut. It gives no external specialist verdict, no change to the 4453d31 assessment and no identification of a bare existential witness.

The [source digests](hashes), [page coverage](section-pages.tsv) and [pixel comparison](page-check.tsv) refer to the frozen object, before the wording clarification. The report has SHA-256 `7fa452fb1246814f8d80c91df6b7268b9d3aba51228e005cf54b2bc0dcda9b55` and is included verbatim. Here is the artifact check in a new temporary directory, from the repository root. It requires pdfLaTeX, latexmk, Python with PyMuPDF and the fonts used by the frozen build. The SyncTeX file numbers in the original script depend on the TeX distribution.

```sh
set -e
dest=$(mktemp -d)
git archive f97a898 manuscripts research/multiscale research/global-causality/GC-001-uniqueness.md | tar -C "$dest" -xf -
cp audit/multiscale/f97a898/{hashes,pages.py} "$dest/"
cd "$dest"
sha256sum -c hashes
python3 manuscripts/ms/assemble.py
sha256sum -c hashes
mkdir build
(cd manuscripts && latexmk -pdf -latexoption=-no-shell-escape -synctex=1 -interaction=nonstopmode -halt-on-error -outdir=../build multiscale.tex)
python3 pages.py
```

The script verifies pagination, matching extracted text and pixels, and the extent of visible text. These checks do not test the validity of a mathematical inference.
