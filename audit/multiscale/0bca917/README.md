# Review of the first full assembly

The [report](referee.md) is the independent AI review of [commit 0bca917](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/0bca9175b3a902e4e43025f88b201e438b7eab40). Its §7 gives the verdict and limits. The referee reused specified earlier work for unchanged components. Neither the 47-page baseline nor a different version of MS is covered. The two sector checks [UE-019](UE-019-frozen.md) and [GC-033](GC-033-frozen-profile.md) have different authors and limited scopes.

The [source digests](hashes), [page coverage](section-pages.tsv) and [pixel comparison](page-check.tsv) refer to the frozen object, before the subsequent corrections. The report has SHA-256 `9ef8a42b820e7971de42e3a845861c50dadd465b7c428f359d1de0b644ef6e55` and is included verbatim. Here is the artifact check in a new temporary directory, from the repository root. It requires pdfLaTeX, latexmk, Python with PyMuPDF and the fonts used by the frozen build. The SyncTeX file numbers in the original script depend on the TeX distribution.

```sh
set -e
dest=$(mktemp -d)
git archive 0bca917 manuscripts research/multiscale research/global-causality/GC-001-uniqueness.md | tar -C "$dest" -xf -
cp audit/multiscale/0bca917/{hashes,pages.py} "$dest/"
cd "$dest"
sha256sum -c hashes
python3 manuscripts/ms/assemble.py
sha256sum -c hashes
mkdir build
(cd manuscripts && latexmk -pdf -synctex=1 -interaction=nonstopmode -halt-on-error -outdir=../build multiscale.tex)
python3 pages.py
```

The script verifies pagination, matching extracted text and pixels, and the extent of visible text. These checks do not test the validity of a mathematical inference.
