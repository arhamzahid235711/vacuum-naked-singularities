# Signed Weyl transport and a distributional vacuum junction

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml) · [Comparison](comparator.json) · [Library](Vacuum/)

This code-only research checkpoint isolates **two local implications** in the analysis of vacuum light cones. The library, statement and solution files are identical to the ones in the [publication branch at b1013f6](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/b1013f65dff6e4e60af259cd88e375ebe87fee7f/formalization). The [working manuscript](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/b1013f65dff6e4e60af259cd88e375ebe87fee7f/paper/main.pdf) describes a much larger proposed theorem. No global instability result, registration or external endorsement is claimed here.

## Local results

**Signed transport.** Fix a positive twist, a first-derivative bound on the drift, and an axial model with an expansion gap. For each positive integer order satisfying the stated gap, there is a tolerance for the first jet. Choose the launch and transition ratios and a bound for the other fields. One constant then controls all mixed derivatives of the scaled extreme component through that order, independently of the positive repair radius, on every classical trajectory satisfying the stated hypotheses. Those hypotheses include a genuine metric and frame realizing vacuum on germs along the trajectory. They require one additional derivative of the first non-extreme component. See [the strip proof](Vacuum/Analysis/SignedStrip.lean).

**Vacuum junction.** For a family of vacuum metrics with uniform first-jet convergence on a product box, assume uniform power envelopes around the moving cuts and uniform convergence away from each fixed neighborhood of the limiting cut. Under the measurability, signature and limit hypotheses of the [junction result](Vacuum/Geometry/WeakCurvature.lean), all curvature components converge strongly in the integral norm. They give the full distributional Riemann tensor on interior tests, including tests crossing the cut, with vanishing Ricci contraction almost everywhere. A singular measure on the cut is thereby excluded. Obtaining these hypotheses for the repaired metrics is a separate problem.

## Reproduction

Use the release in `lean-toolchain`, including its shipped checker binaries, on Linux with Git, Python 3, bubblewrap and a non-root account. Keep the pinned Lake manifest. Run

~~~sh
lake exe cache get
lake build
lake env leanchecker -v Vacuum Solution
./compare.sh
~~~

The comparison stages the sources with fresh project build state, obtains external dependencies and checks the two signatures, their definitions, axiom policy and proof closures in the sandbox. Inspect `build/comparison/comparator.json`. Each public definition has a value. The two intentional theorem-body placeholders are confined to Challenge. The default build of the library and Solution is independent of it. The standalone statements use Mathlib only. The proofs use the local library and its pinned dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [full library audit](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/b1013f65dff6e4e60af259cd88e375ebe87fee7f/verification/check-lean.sh) runs in the publication layout.

## Provenance and rights

[Arham Zahid](https://github.com/arhamzahid235711) is the repository maintainer. His proposed human authorship remains subject to personal review and eligibility. AI assistants performed extensive mathematical research, developed proofs, prepared the exposition and formalization, and carried out internal checks. No personal verification, signed declaration or submission is implied. See the [research history](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/0c03fd2c651e419574a9b996eeac92c838524e3d) and metadata for the exact scope.

The original software in this snapshot is licensed under the [Apache License, Version 2.0](LICENSE) to the extent of rights held. External packages retain their respective licenses and credits. They are referenced through the manifest and are not vendored. No license to the separate manuscript or any third-party publication is granted by this code snapshot.
