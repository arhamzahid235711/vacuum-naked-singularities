# Formalization pause, 27 December 2026

The theorem in [Statement.lean](../formalization/Vacuum/Instability/Statement.lean) is a proposition. **There is no machine-checked proof of the principal theorem.** The last integrated library is [7d8d6e6](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/7d8d6e63596af7d9147c5697c001fff24a22d44f). See [progress](../docs/progress.md), the [correspondence index](../docs/manuscript-index.md), [reviews](../docs/derivations) and [verification records](../verification/records). They accompany the manuscript in this archive. Any later conventional manuscript needs a new correspondence review.

The snapshot adds 24 source files in the normal library directories. The [manifest](pending.sha256) lists the additions. Each worker reported checking the individual modules locally. The additions have **no integrated build, collective axiom audit or replay**. The umbrella import, public audit and paper index remain those of the integrated parent. The last independent comparison covers only two local results. The earlier historical tree, review scope and corrections remain at [0c03fd2](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/0c03fd2c651e419574a9b996eeac92c838524e3d).

## Resumption

Create a new branch from the pinned archive commit. Use the pinned toolchain and dependencies in [formalization](../formalization/README.md). From that directory run `sha256sum -c ../resume/pending.sha256` to identify the unintegrated files. Check the modules in dependency order, reconcile the imports in Vacuum.lean and rerun the [project checks](../verification/README.md) before relying on them.

* Geometry continues the quantitative development of the parallel and geodesic transport bounds through TubePost. Optical realization, the highest derivatives of the shift, the complete energy budget and uniform continuation still need proof.
* Repair continues the localized wave equations through CommutedVariable. The conformal system, its compatible data, constraint propagation and spacetime coverage remain to be constructed.
* Cap adds the polar collar at the exact shell endpoint, joint selection and radial curvature calculations through SeamSlab and WeylColumns. Central comparison, the actual limiting geometry and the complete fixed-point application remain open.
* Exterior ends at the integrated PhysicalDamping module. Next prove the projected prescription's limiting shear, retaining its degree-one freedom. Then supply the lower equations and characteristic development.

[Worker notes](worker-notes) and [geometry logs](geometry-logs) are historical, with original paths and intermediate statuses. [Variants](variants) preserves older or alternative sources from those workspaces, including colliding module names. Keep them outside the active import path. No private build caches or environment files are needed.
