# Lean library

The project uses Lean 4.37.1 and the checked-in Lake manifest. Use the pinned toolchain and keep the manifest unchanged when reproducing a result. From the repository root run

~~~sh
(cd formalization && lake exe cache get)
verification/check-lean.sh
verification/check-lean.sh --external
~~~

The first check builds the library, checks the axiom closure of its imported declarations, checks that the inventory reaches the Lean modules in the project and replays them with Lean's own kernel. The extended run exports the named public declarations and their dependencies. It rechecks the export with Lean, con-ron in verified mode and NanoDa. No plain-text search is used as evidence of axiom closure. The only permitted axioms are propext, Classical.choice and Quot.sound.

* [Angular geometry](Vacuum/Geometry/Screen.lean) defines the cut metric operations and entrywise derivative in a fixed orthonormal frame.
* [Moving strips](Vacuum/Analysis/SignedFront.lean) gives the scalar continuous-density estimate and the square-integrability threshold. It takes the geometric pointwise bounds as hypotheses.
* [Optical end](Vacuum/Global/OpticalEnd.lean) proves the causal tangent inequality, barrier argument, scalar homogeneous null ODE and a physical affine length integral bound.
* [Marked cut](Vacuum/Global/MarkedCut.lean) proves the scalar stabilizer and graph maximum arguments given the geometric identities.
* The earlier [horizon recurrence](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/formalization/Horizon.lean) concerns the separate black-hole construction. It is preserved in the archive.

The [problem statement](../docs/baseline.md) records the much wider scope of the proposed spacetime theorem. An implication proved here with explicit assumptions gives no assurance that a proposed solution of the Einstein equations meets them. The principal theorem is not yet formalized.

Mathlib is pinned to 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. The proof-side fixed-point library is Dingchuan Zheng's [SpernerBrouwer](https://github.com/DINGCHUAN-ZHENG/SpernerBrouwer/tree/77683493231774aeae9103577fec93f107cf45f0), originally for Lean 4.36.0. Its Convex module builds here with the top-level 4.37.1 Mathlib and that release's transitive pins. Avoid a partial Lake update that would select the older indirect packages.

## Two local theorems in Comparator

[Challenge.lean](Challenge.lean) has only Mathlib imports. All definitions have values. The only statement holes are the two required theorem bodies. The default build and the kernel audit use [Solution.lean](Solution.lean), which imports the proof library and has no dependency on Challenge. It repeats the public definitions so Comparator can compare the entire statement, including its supporting definitions. Its conversion lemmas transfer the Lorentz metric, frame, jet bounds and shell assumptions field by field. The curvature and connection expressions reduce to the library formulas.

* `Marked.Extreme.uniform_extreme_estimate` derives the singular mixed estimate from hypotheses on a classical strip. It includes the Bianchi equation of a realized vacuum frame.
* `Marked.Geometry.Lorentz.vacuum_junction` uses uniform convergence of the metric and first derivatives and quantitative moving-cut bounds on all curvature components. It derives the distributional Riemann tensor on the crossing box.

From the repository root run `verification/compare.sh` as a non-root Linux user with bubblewrap, Git, Python 3 and the pinned Lean distribution on the path. The script stages the sources in a fresh directory, obtains external packages and Mathlib cache, and runs the official Lake Comparator with the shipped Con-Ron and NanoDa executables. The project modules are compiled inside Comparator's sandbox. Inspect `build/comparison/comparator.json` for every stage. This local check does not reproduce a protected registry run.

The [metadata](formalization.yaml) describe these two statements only. They are provisional, with human review and authorization to submit still pending. The registry snapshot must have a single Apache-2.0 license at its root. The research repository includes a separately licensed manuscript.
