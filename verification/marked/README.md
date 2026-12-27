# Checks of the 200-page MS manuscript

The [reviewed commit](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/a8d79daa6deddef71c213dc21c15c21997d53c88) is `a8d79daa6deddef71c213dc21c15c21997d53c88`. Its [last review](../../audit/multiscale/ed98b84/addendum-a8d79da.md) specifies the exact PDF, TeX body and dependency list. The [previous report](../../audit/multiscale/ed98b84/referee.md) checks the supplied case. See the [review index](../../audit/README.md) for the scope of the earlier assessments.

## Reproduction

In an unmodified checkout of this record, use Python 3 with SymPy, NumPy, SciPy and PyMuPDF, Latin Modern, TeX Live and latexmk. For Lean use 4.19.0 and Mathlib v4.19.0 as described in [formalization](../../formalization/README.md). We used PyMuPDF 1.26.6 and the [documented build environment](../1e077bc/versions.txt).

```sh
python3 verification/marked/check.py --build
python3 audit/multiscale/2b1807f/verify.py
make experiments
make lean
```

[The first script](check.py) checks the recorded files, dependency order and reachability. It builds in a temporary directory, regenerates the TeX and compares page text and pixels. A different TeX installation can change line breaks. Omit `--build` to check only files and dependencies. The two last checks have [experiment](experiments.log) and [Lean](lean.log) logs. The independent [referee calculation](../../audit/multiscale/2b1807f/verify.py) reuses the earlier script under `prev/`.

## What is checked

* [Signed transport](../../experiments/verify_signed_front.py) checks the scalar and angular identities, affine conversion exponents and optical graph formulas. The plane wave example in the [ten-script run](experiments.log) exhibits concentration in a weaker norm. The manuscript instead proves a common first jet and an integrable curvature bound.
* [Marked cone](../../experiments/verify_marked_cut.py) checks the magnetic moment, contractions, bivector action, affine connection and graph signs. [The degree-two calculation](../../experiments/verify_short_cone.py) checks the round projection and samples GC-030 (1) at a single nonzero cut. The values under refinement go from 0.145530 to 0.145631. This numerical test is separate from the proof by analytic continuation.
* [Lean](../../formalization/README.md) verifies the listed limited deductions, including the moving-strip bound and the [boost and strict graph arguments](../../formalization/MarkedCut.lean). The geometric equations and the estimates producing their hypotheses are conventional mathematics. The code does not verify the spacetime theorem.

## Files retrieved from GitHub

Each record begins with the exact commit. Rows contain the SHA-256 digest, byte count and path. The parent compared blob IDs and sizes at the contents endpoint, then decoded the returned bytes or the corresponding blob and compared them to the Git object. These are targeted checks of [15b38a9](github-15b38a9.txt), [2b1807f](github-2b1807f.txt), [ed98b84](github-ed98b84.txt) and [a8d79da](github-a8d79da.txt). The final record contains the manuscript and all five generated TeX files, the generator, target, theorem, dependencies, changed proofs and reports available at that commit. It predates the signed addendum on that exact revision.

## Download and review records

The [source and review bundle](../../archive/delivery/ms-a8d79da.zip) is a Git archive of 231 selected files at [e0b2734](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/e0b27344cc84f4f5f4bf50952084d2cfdf66d449). Unzip it and run the reproduction commands above from the contained directory. The [clean build](clean-build-a8d79da.txt) matched the text and renderings of all 200 pages. The experiment and Lean runs from the extracted bundle reproduced the two logs above. See the [GitHub readback](github-e0b2734.txt) for the exact files checked at that revision.

[Build logs](builds) use the manuscript commit as the filename. The referee's page records are grouped by version in [14d72e9](../../audit/multiscale/14d72e9), [15b38a9](../../audit/multiscale/15b38a9), [2b1807f](../../audit/multiscale/2b1807f), [ed98b84](../../audit/multiscale/ed98b84) and [a8d79da](../../audit/multiscale/a8d79da). These tables describe source locations and PDF reproduction. See the [review index](../../audit/README.md) for mathematical assessments.
