# Checks tied to the 191-page assembly

The mathematical source commit is [f97a898](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/f97a8982c2f4b06cec520f8b6fd9eb58e891e61d). The additional local validation code is versioned with this note.

* [GitHub files](github-files.txt) records the commit, then SHA-256, byte count and repository path. The GitHub contents API gave the repository blob id and size at the pinned commit. File bytes came from that endpoint or, for the large PDF, its Git blob API. Each downloaded byte string was compared with the local object. This check covers the listed artifacts.
* Running `make multiscale` on an export of the source inputs produced a 191-page PDF. The regenerated LaTeX includes were byte-identical to the pinned files. Each page had the same extracted text as the committed PDF. PDF container metadata may vary.
* [Signed estimate](signed-front.log) records `python3 experiments/verify_signed_front.py`. [Interface](interface.log) records `python3 experiments/verify_multiscale.py`, including the concentrating plane wave test. See [experiment scope](../../experiments/README.md).
* [Lean output](lean.log) records `make lean` with the Mathlib checkout and Lean toolchain in [formalization](../../formalization/README.md). It includes the moving-strip estimate and the scalar thresholds for the affine density. No formalization of the vacuum system or global geometry is asserted.

These are reproducibility and component checks. The status of the spacetime argument is in the [review record](../../audit/README.md).

The [14d72e9 readback](github-14d72e9.txt) uses the same GitHub check after the MS-R6 clarification. A clean build of the exported sources matched the archived 191 pages in text and rendered pixels. The [independent addendum](../../audit/multiscale/f97a898/addendum-14d72e9.md) gives the precise changes reviewed and its limits.
