# Vacuum naked singularities and complete future null infinity

**AI-generated mathematical research in progress.** This repository preserves a proposed nonlinear approximation theorem for a restricted family of vacuum spacetimes. No general resolution of Penrose's weak cosmic censorship conjecture is claimed.

[Current manuscript (PDF)](manuscripts/multiscale.pdf) · [Source and reviews (ZIP)](archive/delivery/ms-a8d79da.zip) · [LaTeX](manuscripts/multiscale.tex) · [Included sources](manuscripts/ms) · [Theorem MS](research/multiscale/MS-theorem.md) · [Dependency graph](research/multiscale/DEPENDENCIES.md) · [Review index](audit/README.md) · [File manifest](MANIFEST.md)

## The problem

For the four-dimensional vacuum Einstein equation $\operatorname{Ric}(g)=0$, Rodnianski and Shlapentokh-Rothman (RSR), and Shlapentokh-Rothman (SR), constructed twisted self-similar geometries with an incomplete future end. Can one find arbitrarily small, constraint-preserving perturbations whose maximal developments have complete future null infinity? The choice of initial surface, topology, asymptotic end and admissible extensions matters.

The [research branch](https://github.com/arhamzahid235711/vacuum-naked-singularities/commits/research/vacuum-instability/) includes the [200-page MS assembly](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/a8d79daa6deddef71c213dc21c15c21997d53c88). Read [the fixed problem](research/multiscale/TARGET.md), [status](STATUS.md) and [dependency graph](research/multiscale/DEPENDENCIES.md) alongside it. All reviews here are internal AI assessments. Human specialist review remains outstanding.

## Current claim, with its quantifiers

[The full statement](research/multiscale/MS-theorem.md) treats two prescriptions separately. One fixes the two projected axial curls in the actual regular vertex directions. The other fixes the normalized azimuthal shift in conformal cut angles. Fix the profile shape, sufficiently small nonzero twist, homothetic solution, marking and [whole outgoing continuation](research/multiscale/GC-024-whole-cone.md), including the shifted overlap of RSR §8, before taking the repair scale to zero. The shorter [completion (F)](research/multiscale/MS-4-fixed.md) is a separate example. [GC-030](research/multiscale/GC-030-short-nonidentity.md) compares the prescriptions.

The marked initial surface is one complete outgoing characteristic cone from a regular vertex. Identify its direction sphere by the vertex tetrad, with round metric $q$, and use affine parameter $\lambda$. Write $\phi=(\det_q\gamma)^{1/4}$, $c=\phi^{-2}\gamma$ and $S=c^{-1}\partial_\lambda c/2$.

The proposed distance on realizable marked cut data is

$$
d_{\mathrm{opt}} =
\|\Delta c\|_\infty+
\|\Delta(\gamma/\lambda^2)\|_\infty+
\|\Delta\phi'\|_\infty+
\sup_{\xi\in S^2}\left(\int_0^\infty
\lambda|\Delta S(\lambda,\xi)|_q^2\,d\lambda\right)^{1/2}.
$$

The supremum is outside the integral. In this distance the draft claims the following for every fixed member of this family.

1. A reference development is extension-maximal in the specified collared class and fails the designated-end test. On a sequence of affine cuts escaping to infinity some normalized inward null lengths stay bounded.
2. For every sufficiently small $a>0$ there are smooth constraint-preserving marked cone data converging to the reference in $d_{\mathrm{opt}}$ as $a\downarrow0$. The raywise $L^p_\lambda$ distances of the shears converge to zero uniformly in direction for $1\le p<6$. The limiting area slopes converge uniformly and the approximants have a common positive lower bound on $\phi'$.
3. Each of the constructed smooth interiors is claimed to have infinite future physical affine length for **every** interior null initial tangent (NC). The inward normal at every positive marked cut also has infinite length, which implies completeness of the designated end (End). Exclusion of a proper collared extension uses (NC) in the four-null-segment argument. The separate universal maximal comparison is restricted to the regular class MG.

**Stronger convergence in (MS.6).** For the chosen axial twists set $\sigma=\epsilon^2/64$ at fixed nonzero amplitude. In $\tau=\lambda/(1+\lambda)$ the normalized cut geometry is claimed to converge in joint $C^{1,\beta}$ for $0<\beta<\sigma$, with second derivatives converging in raywise $L^p$ uniformly in direction for $1\le p<1/(1-\sigma)$. This gives uniform shear convergence and a vanishing ray supremum of the integral of $\lambda$ times the absolute difference of the outgoing curvature endomorphisms. The [proof](research/multiscale/MS-6-damping.md) uses a seed-dependent damping constant on the reversed evolution only. [MS-R6](research/multiscale/MS-R6-distinct.md) shows why the convergence excludes a surface impulse while the ordinary joint $L^2$ curvature norms diverge. This divergence holds on every compact neighborhood of the entire rough cut $\lambda=\Lambda_H(\xi)$, with the joint measure $d\lambda\,dA_q$. It does not give a lower bound on individual rays.

[GC-028](research/multiscale/GC-028-exact-data.md) and [GC-029](research/multiscale/GC-029-theorem-scope.md) distinguish geometric normalization from mutually inconsistent printed coefficients. For each of the two direct solutions, [GC-027k](research/multiscale/GC-027-fixed-seed.md#gc-027k-the-individual-sr-estimates-on-the-constructed-interior) verifies the selected individual SR estimates and the spherical lapse normalization. A supplied solution must meet the [first individual test](research/multiscale/GC-023-condensed.md) or the [conformal twist test](research/multiscale/GC-037-supplied.md). It is compared using its own marking and complete data. Existence of the direct families is proved separately in the draft.

[MS-R7](research/multiscale/MS-R7-marked.md) identifies a second full product from the **same entire marked affine cut metric**. The second product has a regular axis, a homogeneous double-null interior, the specified affine regularity through the incoming cone and a full regular optical exterior. The proof recovers the earlier geometry and terminal cut without prescribing equal crossing locations or equal nonaffine clocks. For the less structured comparison in [MS-R4](research/multiscale/MS-R-reference.md) agreement on the earlier piece and crossing is still required. Uniqueness from the seed alone is not claimed. An initial spacelike ball is used locally for repair. No conclusion is drawn for the full set of published representatives, perturbations of a complete smooth asymptotically flat spacelike slice, fixed ADM charges, open-dense censorship or universal rough uniqueness.

## Proof status

| Step | Scope and evidence |
|---|---|
| Background | [GC-018](research/multiscale/GC-018-local.md) first constructs the exterior alone. The argument constructs the interior by the reversed evolution, [cap comparison](research/multiscale/UE-014-homogeneous-cap.md), [angular regularity](research/multiscale/UE-016-stationary-lift.md), [emitted cut](research/multiscale/MS-7-emitted.md) and [fixed point](research/multiscale/GC-027-fixed-seed.md). This avoids assuming the disputed source step in [the review of GC-023](audit/multiscale/GC-023/independent.md). |
| Repair, evolution and convergence | [UE-001](research/multiscale/UE-001-initial.md), [UE-002](research/multiscale/UE-002-bootstrap.md) and [UE-003](research/multiscale/UE-003-continuation.md) give the proposed estimates and continuation. Exact Cauchy uniqueness is used on **identical limiting punctured data**. Positive-scale repairs use continuous dependence. |
| Interface and marking | [GC-013](research/multiscale/GC-013-interface.md), [GC-014](research/multiscale/GC-014-comparison.md) and [MS-6](research/multiscale/MS-6-damping.md) distinguish the corrected trace from the signed transport and integrable transverse derivative needed to exclude an impulse. [UE-005](research/multiscale/UE-005-vertex.md) and [UE-006](research/multiscale/UE-006-outer.md) recover the marked cones. |
| Identifying the marked data | [UE-024](research/multiscale/UE-024-centre.md) detects the axial magnetic curvature at the vertex. [GC-040](research/multiscale/GC-040-axial.md) propagates the symmetry of the traces to the regular centre. [MS-R7](research/multiscale/MS-R7-marked.md) uses the vertex curvature, two null graphs and a common optical chart. |
| Future and reference | [MS-5a–d](research/multiscale/MS-5-slab.md) recovers the conformal geometry and restarts at a finite last cut. [MS-5e–h](research/multiscale/MS-5-end.md) treats the entire physical future. [MS-R](research/multiscale/MS-R-reference.md) gives a separate reference argument. [MS-R5](research/multiscale/MS-R5-product.md) treats the full optical product. [Direct comparison PC](manuscripts/ms/comparison.tex) replaces the step questioned in [the comparison recheck](audit/multiscale/RECHECK.md). |

The [15b38a9 review](audit/multiscale/15b38a9/referee.md) raised a qualification about supplied interiors. The [2b1807f review](audit/multiscale/2b1807f/referee.md) examined the new vertex and symmetry proofs for those cases. The [ed98b84 report](audit/multiscale/ed98b84/referee.md) checks the mass and short-continuation calculations. The [a8d79da addendum](audit/multiscale/ed98b84/addendum-a8d79da.md) covers the exact current text and reuses the previous reviews of unchanged material. The reviewer identified no blocking defect within the stated hypotheses. These are internal assessments by the same AI reviewer. See [verification of the marked comparison](verification/marked/README.md).

The [first full review](audit/multiscale/0bca917/referee.md) concerns the 188-page predecessor. The [change review](audit/multiscale/f97a898/referee.md) covers the selected interior test, full outgoing affine range and curvature distinction in the 191-page revision and reuses the earlier assessment of unchanged components. The [addendum on 14d72e9](audit/multiscale/f97a898/addendum-14d72e9.md) checks the final clarification about the neighborhood and measure in the last assertion. See the [review chronology](audit/README.md) for the exact versions and [targeted checks](verification/f97a898/README.md) for their scope. The [71449ec assessment](audit/multiscale/71449ec/00-verdict.md) and [1e077bc change review](audit/multiscale/1e077bc/addendum-1e077bc.md) found no blocking step within their stated scope. Neither finding establishes correctness. The [sector reviews](audit/README.md) identify the particular versions and dependencies checked. Limited formal and computational results are described separately below.

## Earlier paper and negative results

The [47-page baseline](archive/delivery/baseline-4453d31.pdf) at **4453d31** uses distant pulses, horizon matching and a Schwarzschild end to study weaker characteristic topologies. Its [45-page referee report](audit/4453d31/referee3-4453d31.pdf) gives a conditional assessment of that version only, with named SR and RSR source qualifications and minor repairs. The [clarified paper](manuscripts/bridge.pdf) and [its TeX](manuscripts/bridge.tex) include later edits. The earlier approach permits degeneration of the final area slope. The weighted quadratic shear detects that loss via Raychaudhuri. A separate fixed-mass variant gives up pointwise control of shear. These differences motivate the current construction.

See [obstructions](research/failed-approaches), [counterexamples](research/counterexamples), [open problems](research/open-lemmas), [working arguments](research), [literature ledger](references/README.md), [archival index](archive/README.md) and [AI provenance](PROVENANCE.md). The earlier internal reviews and the later multiscale reviews are separate records.

## Reproduce the work

Use Python 3 with SymPy, NumPy and SciPy, TeX Live with Latin Modern and latexmk, and Lean 4.19.0 with Mathlib v4.19.0. [Exact tool versions](verification/1e077bc/versions.txt) and [the build record](verification/README.md) are provided. From a full clone, check integrity before rebuilding.

```sh
python3 verification/manifest.py
sha256sum --quiet --check verification/files.sha256
python3 archive/check.py
python3 -m pip install sympy==1.14.0 numpy==2.3.5 scipy==1.17.0
make multiscale
make paper
make experiments
(cd formalization && lake update && lake exe cache get)
make lean
```

With a matching prebuilt Mathlib checkout, set `MATHLIB_DIR` to its path instead of running the Lake setup. Use `make verify` for both papers, the experiment suite and the four Lean modules. [Formalization](formalization/README.md) states exactly which algebraic, causal-barrier, affine-integral and terminal-cut results compile. [Experiments](experiments/README.md) explains the symbolic and numerical evidence. No machine check here covers the full Einstein evolution. The [manifest](MANIFEST.md) explains the archive, exclusions and historical versions.
