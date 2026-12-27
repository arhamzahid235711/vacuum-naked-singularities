# Marked null cones and twisted self-similar vacuum singularities

**Archived partial formalization** · [Pause record and unintegrated sources](resume/README.md) · [Current conventional manuscript](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/main)

[Working manuscript](paper/main.pdf) · [Source](paper/main.tex) · [Proposed theorem](paper/sections/statement.tex) · [Lean proposition](docs/principal.md) · [Statement index](docs/manuscript-index.md) · [Correspondence](docs/formalization-map.md) · [Archived manuscript](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/manuscripts/multiscale.pdf) · [Precise problem](docs/baseline.md) · [Lean library](formalization/) · [Verification record](docs/progress.md) · [Review history](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/README.md)

**Publication branch · work in progress.** The manuscript proposes a characteristic approximation theorem for a restricted family of four-dimensional vacuum solutions. The complete Einstein theorem has not been machine verified. Internal AI reviews concern the exact revisions they name.

## The mathematical question

Can a vacuum light cone with a genuine regular vertex and an incomplete future end be approximated by smooth constrained cones with future-null-complete developments? The proposed construction fixes the marking, the nonzero twist and the entire outgoing continuation before the repair scale tends to zero. It distinguishes prescribing two geometric curls in axis directions from prescribing a conformal shift.

The convergence problem is global along the marked generators. It includes the affine derivative of the area radius, a weighted quadratic shear integral on each ray, a uniform positive lower bound for the limiting slopes and additional subcritical curvature estimates. Completeness for every interior null geodesic, completeness at the designated end and maximality in the specified extension class are separate assertions. The theorem would address individual characteristic data. It would give neither generic censorship nor fixed ADM mass perturbations on a complete spacelike slice.

## Reproduction

Run `make check-paper` from the repository root to reproduce the working PDF from a TeX-only source archive and check the numbered statements against their index. The build uses pdfLaTeX, Latin Modern, TikZ and the packages listed in the [preamble](paper/main.tex). See the [recorded output](verification/records/paper.txt) for the engine and checksums. See [verification instructions](verification/README.md) for the editing workflow. The editorial revision and the review of its proofs are ongoing.

See [build and verification instructions](formalization/README.md) for the pinned Lean project. The [immutable archive](docs/baseline.md) retains the complete earlier tree, source ledgers, mathematical working notes, older manuscripts, checks and scope of each review. New results and unresolved hypotheses are tracked in the [verification record](docs/progress.md).

## Credits and terms

Arham Zahid maintains the repository. AI systems contributed to the mathematical research, proof drafting, exposition, formalization and internal checks. Human review and authorship confirmation remain pending. See [authorship and submission notes](docs/submission.md), [historical provenance](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/PROVENANCE.md) and the [license notice](LICENSE). The original software is under Apache-2.0 and the original manuscript and figures under CC BY 4.0 to the extent of the maintainer's rights.
