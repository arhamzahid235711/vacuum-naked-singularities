# Verification record

The [scope and archived revision](baseline.md) were fixed in 21a0ddb. No archival review transfers to changed statements or proofs. This is an internal AI-assisted research branch. The publication gate remains closed.

## Toolchain and initial reproduction

The first port uses Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36) and the revisions in [the manifest](../formalization/lake-manifest.json). Initial testing used a shared checkout of the pinned Mathlib release with its downloaded cache, so it provides no clean-checkout claim.

* The 4.19 optical module initially failed at the inverse derivative, inverse-product rewrite, power derivative and energy derivative. The port uses the power derivative import and explicit pointwise function equalities. The other two manuscript modules built after the module and import changes.
* Updating the fixed-point dependency in isolation selected its older indirect pins. The manifest restores Mathlib 4.37.1's exact transitive dependencies. The separate command `lake build SpernerBrouwer.Convex` succeeded. This dependency supplies a fixed-point theorem. Its hypotheses still need proofs in the geometric application.
* [Initial build and replay](../verification/records/initial.txt) records the command `verification/check-lean.sh --external` before extending the analytic library. Lean's module interface hides theorem bodies, so the inventory classifies proof terms by their types, checks all project declarations in the imported environment and exports the named public set separately. The initial NanoDa configuration had a pretty-printing error. Explicit output to standard output fixed it without changing the axiom list. Counts differ between checkers because they count the constituent constants differently.

## Release blockers

The marked-cone Einstein statement has no complete Lean proof. In particular the constraint repair, mixed evolution, homogeneous cap inversion, rough interface, causal extension, prescribed global product and physical completeness require proofs at the level of the actual geometries. The earlier [proof inventory](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/research/multiscale/DEPENDENCIES.md) identifies the component arguments and external results to be checked. No conclusion about general cosmic censorship follows. Further gates include a completed correspondence, an independent audit of the exact revision, a clean build, official comparison of the intended theorem and [human declarations](submission.md) before any outside submission.
