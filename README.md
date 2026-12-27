# Vacuum naked singularities and complete future null infinity

**AI-generated mathematical research in progress.** This repository preserves a proposed nonlinear approximation theorem for a restricted family of vacuum spacetimes. No general resolution of Penrose's weak cosmic censorship conjecture is claimed.

[Current manuscript (PDF)](manuscripts/multiscale.pdf) · [LaTeX](manuscripts/multiscale.tex) · [Included sources](manuscripts/ms) · [Theorem MS](research/multiscale/MS-theorem.md) · [Dependency graph](research/multiscale/DEPENDENCIES.md) · [Review index](audit/README.md) · [File manifest](MANIFEST.md)

## The problem

For the four-dimensional vacuum Einstein equation $\operatorname{Ric}(g)=0$, Rodnianski and Shlapentokh-Rothman (RSR), and Shlapentokh-Rothman (SR), constructed twisted self-similar geometries with an incomplete future end. Can one find arbitrarily small, constraint-preserving perturbations whose maximal developments have complete future null infinity? The choice of initial surface, topology, asymptotic end and admissible extensions matters.

The [latest commits](https://github.com/arhamzahid235711/vacuum-naked-singularities/commits/main/) and [checkpoint tags](https://github.com/arhamzahid235711/vacuum-naked-singularities/tags) give the full history. The revised manuscript adds [signed curvature transport and stronger convergence](research/multiscale/MS-6-damping.md) to the direct spacelike comparison PC and the last-cut checks of [a73de6b](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/a73de6bbf357421d0bba48e0d3e05be8ff9311fb). The last version covered by the dated change review is [1e077bc](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/1e077bc99b8f3f3038f932753d2ad3495f0a9afe). The [preservation checkpoint](https://github.com/arhamzahid235711/vacuum-naked-singularities/commit/31645299443dba111ab06431b450495e494380b1) includes earlier working copies, reports and verification logs. [STATUS](STATUS.md) records additional reviews and outstanding checks. All reports are internal AI reviews. Human specialist review remains outstanding.

## Current claim, with its quantifiers

[The full statement](research/multiscale/MS-theorem.md) specifies two small nonflat axial curl seed profiles, the orders and geometric normalization of the SR interior and RSR-type exterior, the earlier crossing germ and the [continuation (F)](research/multiscale/MS-4-fixed.md). Fix the profile shape, take a sufficiently small nonzero amplitude, and fix the entire outgoing reference before sending the repair radius to zero. The marked initial surface is one complete outgoing characteristic cone from a regular vertex. Identify its direction sphere by the vertex tetrad, with round metric $q$, and use affine parameter $\lambda$. Write $\phi=(\det_q\gamma)^{1/4}$, $c=\phi^{-2}\gamma$ and $S=c^{-1}\partial_\lambda c/2$.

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
2. There is a sequence of smooth, admissible, constraint-preserving marked cone data converging to those data in $d_{\mathrm{opt}}$. The raywise $L^p_\lambda$ distances of the shears converge to zero uniformly in direction for $1\le p<6$. The limiting area slopes converge uniformly and the approximants have a common positive lower bound on $\phi'$.
3. Each of the constructed smooth interiors is claimed to have infinite future physical affine length for **every** interior null initial tangent (NC). The inward normal at every positive marked cut also has infinite length, which implies completeness of the designated end (End). Exclusion of a proper collared extension uses (NC) in the four-null-segment argument. The separate universal maximal comparison is restricted to the regular class MG.

**Stronger convergence in (MS.6).** For the chosen axial twists set $\sigma=\epsilon^2/64$ at fixed nonzero amplitude. In $\tau=\lambda/(1+\lambda)$ the normalized cut geometry is claimed to converge in joint $C^{1,\beta}$ for $0<\beta<\sigma$, with second derivatives converging in raywise $L^p$ uniformly in direction for $1\le p<1/(1-\sigma)$. This gives uniform shear convergence and a vanishing ray supremum of the integral of $\lambda$ times the absolute difference of the outgoing curvature endomorphisms. The [proof](research/multiscale/MS-6-damping.md) uses a seed-dependent damping constant on the reversed evolution only.

The [source comparison](research/multiscale/GC-022-named-source.md) explains why (F) is a particular geometric completion. The proof for an already prescribed exterior requires exactly the matching data, full earlier geometry, regularity and past conditions in MS-R4 and the longer-profile hypotheses where applicable. The arXiv displays contain normalization discrepancies. Their mutually inconsistent coefficients cannot be assumed simultaneously. An initial spacelike ball is used locally for repair. No conclusion is drawn for the full set of published representatives, perturbations of a complete smooth asymptotically flat spacelike slice, fixed ADM charges, open-dense censorship or universal rough uniqueness.

## Proof status

| Step | Scope and evidence |
|---|---|
| Background | The [seed and junction analysis](research/multiscale/GC-017-reference.md) relies on specified SR interior existence and regularity. [GC-018](research/multiscale/GC-018-local.md) constructs the required bounded-ratio exterior using smooth strips. [GC-023](research/multiscale/GC-023-interior-input.md) reduces the required estimates subject to the [external source issues found in review](audit/multiscale/GC-023/independent.md). An [alternative intrinsic corner](research/multiscale/GC-025-intrinsic-corner.md) is under development. |
| Repair, evolution and convergence | [UE-001](research/multiscale/UE-001-initial.md), [UE-002](research/multiscale/UE-002-bootstrap.md) and [UE-003](research/multiscale/UE-003-continuation.md) give the proposed estimates and continuation. Exact Cauchy uniqueness is used on **identical limiting punctured data**. Positive-scale repairs use continuous dependence. |
| Interface and marking | [GC-013](research/multiscale/GC-013-interface.md), [GC-014](research/multiscale/GC-014-comparison.md) and [GC-019](research/multiscale/GC-019-no-impulse.md) separate the corrected trace from the additional data and two-sided identification required to exclude an impulse. [UE-005](research/multiscale/UE-005-vertex.md) and [UE-006](research/multiscale/UE-006-outer.md) recover the marked cones. |
| Future and reference | [MS-5a–d](research/multiscale/MS-5-slab.md) recovers the conformal geometry and restarts at a finite last cut. [MS-5e–h](research/multiscale/MS-5-end.md) treats the entire physical future. [MS-R](research/multiscale/MS-R-reference.md) gives a separate reference argument. The [comparison recheck](audit/multiscale/RECHECK.md) records a source issue. The new [direct comparison PC](manuscripts/ms/comparison.tex) avoids that step and needs its own assessment. |

The proof text is conventional mathematics conditional on the named background and evolution inputs. The [71449ec assessment](audit/multiscale/71449ec/00-verdict.md) and [1e077bc change review](audit/multiscale/1e077bc/addendum-1e077bc.md) found no blocking step within their stated scope. Neither finding establishes correctness. The [sector reviews](audit/README.md) identify the particular versions and dependencies checked. Limited formal and computational results are described separately below.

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

With a matching prebuilt Mathlib checkout, set `MATHLIB_DIR` to its path instead of running the Lake setup. Use `make verify` for both papers, the experiment suite and the two Lean modules. [Formalization](formalization/README.md) states exactly which algebraic, causal-barrier and affine-integral results compile. [Experiments](experiments/README.md) explains the symbolic and numerical evidence. No machine check here covers the full Einstein evolution. The [manifest](MANIFEST.md) explains the archive, exclusions and historical versions.
