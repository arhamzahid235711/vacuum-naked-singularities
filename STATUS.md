# Verification status

## Current manuscript MS

After [a73de6b](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/a73de6bbf357421d0bba48e0d3e05be8ff9311fb), the draft includes [MS-6](research/multiscale/MS-6-damping.md) and formula (MS.6). The claimed fixed-seed signed estimate uses only the negative exterior and the uniform repair bounds to control both sides of the front. The passage to a particular reference cone still needs positive-side comparison. The [independent source check](audit/multiscale/GC-023/independent.md) addresses GC-023. It flags doubts in the imported argument. The [intrinsic corner](research/multiscale/GC-025-intrinsic-corner.md) is a separate path to reducing this dependence.

The [theorem statement](research/multiscale/MS-theorem.md) and [proof dependencies](research/multiscale/DEPENDENCIES.md) apply to the [new construction](manuscripts/multiscale.pdf). This is a proposed result under internal review. Its hypotheses, formula (F) for completing the reference, all-interior null completeness claim and restricted comparison classes are distinct from the earlier theorem. The [integrated report on 71449ec](audit/multiscale/71449ec/00-verdict.md) and [change review on 1e077bc](audit/multiscale/1e077bc/addendum-1e077bc.md) give a conditional assessment within the selected small axial family. Both are internal and version-specific. [New comparison issue](audit/multiscale/RECHECK.md) and [alternative proof awaiting review](audit/multiscale/1e077bc/paired.md). The separate [restart audit](audit/multiscale/UE-012-actual-restart.md) supplies the estimates at the final physical corner. [GC-022](research/multiscale/GC-022-named-source.md) separates the fixed (F) completion from the original prescription. [GC-023](research/multiscale/GC-023-interior-input.md) proposes a smaller set of interior input estimates. These additional arguments need their own assessments.

The first preservation checkpoint [3164529](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/31645299443dba111ab06431b450495e494380b1) was independently fetched and checked against the [GitHub API](verification/github-3164529.txt). See the [file manifest](MANIFEST.md) and [review index](audit/README.md) for scope. The latest PDF includes a direct finite-regularity comparison, PC, and the actual terminal strip and sphere details from UE-012. These changes postdate the 1e077bc change review. The new proof uses the common collar in place of a global Sobolev comparison theorem. The following numbered ledger concerns only the earlier construction.

## Earlier paper

Working paper on branch `research/vacuum-instability`. Its claim is a **weak characteristic approximation result**. No general resolution of weak cosmic censorship or fixed-asymptotic stability is claimed. The initial manuscript was internally reviewed by three AI agents. Further sections have separate checks. Independent human expert review is outstanding. All unqualified statements of proof in drafts are claims made within that mathematical text.

## Main dependencies

An arrow from a row to entries in the prerequisites column means the row uses those entries. The rows are ordered so that each internal dependency occurs earlier. Precise quantifiers and proof text appear in the [LaTeX sources](manuscripts/bridge.tex). External references and scope are in the [source ledger](references/README.md).

| ID | Hypotheses and claim | Prerequisites | Status |
| --- | --- | --- | --- |
| NU | Affine vacuum sheet, positive cuts, prescribed shape and corner fields. Triangular constraint ODEs in angular Sobolev spaces. | Vacuum identities, Cz Section 2 | Derived and checked internally |
| HZ | Unit Schwarzschild horizon, compact trace-free seed, two moments and graph. Invertible first variation of incoming fields. | NU, round harmonic analysis | Proof in draft, algebra partly checked in Lean |
| OP | Flat expanding round cone, two profile windows. Second-order optical controls. | NU, HZ spectrum | Proof in draft, initial review |
| BR | Small starting error at round collar. Finite narrowing layer gives nonlinear sphere match. | OP, HZ, implicit function theorem | Proof in draft, initial review |
| NE | Small torsion on the initial round collar, arbitrary finite incoming fields. Constant boost and late matching. | OP, BR intrinsic derivative, HZ | Proof in draft, initial review |
| JT | Affine cut collar in Gaussian null coordinates, angular order at least twice the jet index plus ten. Transport of transverse jets. | NU, vacuum Ricci equations | Proof in draft, initial review |
| TJ | Smooth starting jets, fixed early control. Moment inversion through five extra curvature derivatives. | HZ, NE, JT, direct Ricci identity | Revised after review, partial Lean and exact symbolic checks |
| EX | Two marked initial faces, incoming endpoint omitted, eventually round expanding end and stated finite angular orders. Complete-end approximants. | NE, Luk strip, smooth corner approximation | Internal review. Separate from vertex claim |
| VC | Smooth or smoothable vertex and compact tail, positive slope, marked free-data distance. Realized cone and complete end. | NE, JT, TJ, Luk, reduced Cauchy theory, Schwarzschild rays | Proof in draft, initial review |
| SC | Intrinsic AF free data, positive limiting slope, bounded quadratic decay of shear. Stronger log-time approximation. | VC, uniformized train estimates, uniformization of smooth spheres | Internal argument and companion note |
| SL | Same AF class. Quadratic endpoint obstruction and first category. | Raychaudhuri, SC | Elementary proof in draft |
| AR | Beam area marking and all subquadratic generator exponents. | SC, SL | Proof in draft |
| FM | Eventually constant end, fixed sufficiently large Schwarzschild mass, weaker pointwise derivative requirement. | NU, HZ, JT, TJ, NE boost, VC cap, train bounds from SC | Alternate optical proof in draft |
| RG | Fixed eventually round data with extra Hölder or Sobolev hypotheses. Stronger affine generator norms. | FM scaled variant, VC, explicit RSR bounds for application | Separate proof in draft. Quantitative source bounds matter for Sobolev variant |
| MG | Regular embedded vertex, continuous extension over marked cone, classical collar, spatial Sobolev interior. Universal maximal development. | NU, frame Bianchi identities, Chruściel Cauchy theorem | Internal proof and comparison audits |
| EH | Approximants of VC or FM. Exact event horizon and strict future trapped surfaces. | VC construction, JT, MG, local strips, Penrose for null incompleteness | Internal proof and extension audits |
| MAIN | RSR full cone under the stated regularity, arbitrarily close data with complete designated infinity. | VC, SC, AR, RG Hölder part, MG, EH, SR Theorem 1.3 as input | Candidate theorem for external review |
| SPC | Complete AF vacuum spacelike data, integer order ≥5, prescribed positive replacement mass. | MOT annular theorem, TT conformal method, Cauchy uniqueness | Separate internal proof. Monopole correction incorporated |

The FM use of TJ invokes its late transverse inverse on the new optical map. It does not require the old initial torsion to be small. The original reference nakedness is external input. The paper does not depend on the exploratory local trapping, genericity or differential rotation programs.

## Other records

* [Program ledger](research/synthesis/ledger.md) identifies subsidiary IDs and their dependencies.
* [Verified algebra](research/verified-lemmas/README.md) distinguishes kernel-checked statements from calculations.
* [Open problems](research/open-lemmas/README.md), [negative results](research/failed-approaches/README.md) and [scope counterexamples](research/counterexamples/README.md) specify what is unresolved.
* [Review chronology](audit/README.md) identifies revisions, objections and fixes.

## Continuing research

The [program ledger](research/synthesis/ledger.md) records the post-4453d31 work on mixed estimates, magnetic resonances and a different approach via dispersive regularization of the central puncture. All remain separate from the 47-page baseline. The conormal estimates concern a new stability problem for small spatial data on many dyadic annuli. The central chart, regular continuation, convergence to the background, applicability to the geometric RSR data and the continuation to a complete end require their own verification.
