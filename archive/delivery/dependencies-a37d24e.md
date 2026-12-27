# MS dependency list

**27 December 2026. Integrated candidate under review.** The new statement and assembly are in [MS-theorem](MS-theorem.md). An argument submitted for checking is distinct from a verified implication. The baseline referee report covers only the 47-page paper at 4453d31. It offers conditional support for that weak characteristic approximation under the named SR and RSR inputs, with source caveats and minor repairs. It does not support the nondegenerate theorem below by transfer.

## Reading the graph

Each row below gives the immediate inputs to a proof in this directory unless an external reference or a different path is indicated. Within a numbered proof the subparts are read in order, except that the a priori estimates and continuation are a single bootstrap, and the bounded-ratio estimates are begun on compact strips. A proof marked **local** establishes the indicated implication given its hypotheses. **Draft** means that a proof is supplied and the combined verification is pending. **External** identifies a mathematical input, independent of any referee opinion. **Open** marks an assertion for which this version gives no proof.

| ID | Direct inputs | Output and source | Status |
|---|---|---|---|
| X-SR | SR, arXiv 2204.09891, Theorems 9.1, 16.1, Lemma 16.1, Proposition 17.1 and the construction of the lapse | Regular interior, weighted regularity, symmetry and boundary modes listed in [GC-017a](GC-017-reference.md) | External |
| X-CH | RSR, arXiv 1912.08478v2, Theorem 2.4 | Local rough characteristic evolution with angular regularity and continuation as stated in [GC-016c–d](GC-016-background.md) | External, regularity interpretation being checked |
| X-C | Smooth and finite-order wave and Einstein Cauchy theorems, geometric uniqueness and finite propagation | Classical local Cauchy germs, continuous dependence and spacelike maximal developments on open initial manifolds | External |
| X-L | Luk, arXiv 1107.0898, Definition 2 and Theorems 2 and 5 | A strip from two regular intersecting null sheets, in canonical clocks | External |
| X-M | Chruściel spacelike maximal theorem, Minguzzi arXiv 1709.06494v4 Proposition 2.21 and Theorem 2.45 | Maximal comparison and smooth Cauchy level on a globally hyperbolic proper cone structure | External |
| BG-I | X-SR | [Interior limits and affine chart](GC-011-shells.md) on the interior side, [regular core](GC-015-core.md), [GC-017a–c](GC-017-reference.md) on twist, nonflatness, transport and the sign of the shear equation | Draft |
| BG-E | BG-I, X-CH | [GC-010](GC-010-spatial.md) scaled a priori estimates, [GC-016c–f](GC-016-background.md) launch and bounded-ratio continuation, [GC-017d](GC-017-reference.md) compatible corner and junction | Draft |
| BG | BG-I, BG-E | [GC-011](GC-011-shells.md) both sides and corrected trace on the old front, [GC-017e](GC-017-reference.md) fixed complete reference cone with a controlled regular tail | Draft |
| I | BG for its application, X-C | [UE-001](UE-001-initial.md) and [MS-I](MS-theorem.md) smooth exact local repair, decay and core error (MS.4)–(MS.5), launch and compact continuous dependence | Local |
| II-A | I, vacuum Bianchi and frame equations | [MS-2a–c](MS-2-current.md), [MS-2d](MS-2-energy.md), [MS-2e–g](MS-2-geometry.md) pair current, one correction, Codazzi and transport recovery | Draft |
| II | I, II-A, X-C, X-L | [UE-002](UE-002-bootstrap.md) simultaneous bootstrap, [UE-003](UE-003-continuation.md) continuation of each smooth metric in both orientations. Their domains and order counts supersede the initial MS-2 cap sketch | Draft |
| III-A | II, BG | [GC-013](GC-013-interface.md) trace spaces, product convergence, lower-order flux tightness, distributional Ricci and corrected curvature | Local implication |
| III-B | II, I, BG, X-C | [GC-014a](GC-014-comparison.md) common negative side for the **limit** and old metric, equality of graphs, every causal curve and both radial ends | Local implication |
| III | III-A, III-B, II-A | [GC-014b–c](GC-014-comparison.md), [UE-004](UE-004-limit.md) interior contraction, chart agreement and high tangential convergence | Draft |
| IV | I–III, BG | [UE-005 §§1–4](UE-005-vertex.md) actual vertex, rough crossing and causal coverage, [UE-006 §§1–4](UE-006-outer.md) global cone, shear and slope convergence, regular splice and exact optical overlap | Draft |
| V-A | II, IV, X-L | [GC-012](GC-012-MS5-structures.md) identities (1)–(6), [MS-5a–d](MS-5-slab.md) the compactified slab, regularity for each repair and uniform smallness behind the front | Draft |
| V-B | V-A, IV, X-C | [MS-5e–g](MS-5-end.md) compact spacelike cut, finite auxiliary wave evolution, positive physical region, its null boundary, affine lengths and complete past coverage. Paetz 1306.6204 §3.1 is used for necessary reduced equations only | Draft |
| MG | X-C, X-M, regular cone constraints | [Marked regular maximal comparison](../../manuscripts/maximal.tex) from the earlier paper, used only within its stated regularity | Separate proof |
| V | V-B, MG | [MS-5g–h](MS-5-end.md) regular maximal comparison and a direct no-extension argument using four future null segments | Draft |
| R | BG, II, IV, V-A | [MS-R1–3](MS-R-reference.md) open negative future-side limit and earlier piece, bounded affine lengths, shrinking-loop obstruction, all possible future exits | Draft |
| R4 | R, X-C, X-M, MG collar argument, common regular crossing germ and identical data | [MS-R4](MS-R-reference.md) comparison to a preassigned later classical development with the stated past condition | Draft, optional |
| MS | BG, I, II, III, IV, V, R, plus R4 for the optional identification | [Integrated statement](MS-theorem.md) approximation by complete ends in the marked global distance including the weighted squared shear and limiting slope | Draft, no final verdict |

## Answers to the six checks

1. At positive scale use continuous dependence only on compact regular collars. Equality follows by exact Cauchy uniqueness after the punctured data converge and a subsequence has been taken.
2. The common region is above the face $y=-v$ and below both graphs, with $0<v<v_0<3$, on whole spheres. Every past curve for the reversed evolution stays off the puncture and the front. The outer end, possible constant-$v$ segments and the tapered added collar are treated in III-B.
3. On each compact positive-scale band $W_2-C_{\bar m}B_m$ is bounded in $C^{0,2/3}_u C^{108}_{v,\omega}$ and converges in $C^{0,\beta}_u C^{107}_{v,\omega}$ for $\beta<2/3$. The connection converges in $L^p_u C^{106}_{v,\omega}$ for $1\le p<6$. III-A specifies the weaker differentiated extreme, relevant products and fluxes. The comparison uses traces of the actual fields in the boundary terms.
4. The spatial core costs $O(\epsilon_0^2(Ma)^{2\sigma})$ in the squared weighted shell integral for $\sigma>0$. Its initial energy at a fixed scale $R$ costs $O_M(\epsilon_0^2(Ma/R)^\delta)$. In IV the vertex and rough-cut contributions to the raywise squared integral on intervals of length $\eta$ are respectively $O(\varepsilon^2\eta^4)$ and $O(\varepsilon^2\eta^{2/3})$. Only identification of the limit gives full convergence.
5. I–II and V-A concern each sufficiently small positive repair. The number of shells may diverge. Ordinary smooth continuation bounds may depend on the repair. The [order ledger](../../audit/multiscale/UE-007-audit.md) separates them from the uniform bounds.
6. Completeness for each member uses V-B and V, independently of the incompleteness test on the reference in R. A local trapped surface or convergence to an old end would not supply it.

**Open and excluded.** Independent verification of the entire new proof is pending. The graph does not give a theorem for every low-order or arbitrary radially rough exterior completion, for a literal inconsistent choice of source coefficients, for smooth asymptotically flat spacelike perturbations, for fixed ADM charges, or for open-dense censorship. The optional literal tuple normalization in GC-017f and the short-margin alternatives in UE-005–006 §5 are not premises.
