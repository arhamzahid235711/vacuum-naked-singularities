# Transport on the whole scalar space from one inverse-height measurement

The 33 files in [the source inventory](../../verification/records/heights.sha256) (2,448 lines) extend audit/labels.sha256. Import Vacuum.Fixed.HeightSolutions. The main statements are Vacuum.Fixed.height_solutions and Vacuum.Fixed.physical_cutoff. Their geometric conclusions are those of Physical.lean, with the same iterated quantifier on \(d,\epsilon\). The corresponding application is GC-027c–e and i in paper/sections/prescriptions.tex at 35af958. For each \(k\ge15\), all scalar transport operators of order \(k\) used by the earlier proof are now constructed. No top-order norm smallness of transport on arbitrary profiles is asserted.

## Measurement and quantifiers

Let \(G\) be the height of the actual equivariant map from the marked directions to the old chart, \(F\) its inverse, \(R(t)=1-t^2\), and \(W(t)=F(t)^2\). At the geometric interface HeightData, the ordinary Relabel.Regular and equivariance of \(G\) are retained, and the two endpoints come from Angles.OnCut. The scalar input SquareMotion is
\[
   \|W-t^2\|_{H^k}\le b,
\]
on the actual closed meridian in the round invariant scalar convention. The same \(b\) is the angleError field required small in the ray limits. Equivalently this measures the displacement of a nonconstant zonal quadrupole up to its normalization. It is a consequence of the corresponding inverse-map angular control in the manuscript. The PDE estimate of that control remains outside this batch.

CanonicalInverse constructs \(F\) by inversion on the closed interval, proving continuity including the poles, reflection symmetry, and interior differentiability. SquareMotion proves \(\|F-t\|_\infty\le (1+4\,\mathrm{chartBound}(0))b\). The enlargement factor is fixed. The ray limits permit shrinking \(d\) first and then \(\epsilon\) so the analytic smallness required below holds on the whole trial domain. No uniform bound on the norm of the resulting transport operators as the trials vary is used.

## Analytic argument

* Divided through Hardy. For a smooth test \(f\), even on \([-1,1]\), set
\[
 D f=f'/(2t),\quad E f=(f-f(0))/t^2,\quad P f=(f(1)-f)/R.
\]
Divided differences expressed as parameter integrals give smooth extensions. With \(q=Df,\ h=1-3t^2,\ \Delta f=(R f')'\), the identity
\(h q\Delta f=(1+3t^4)q^2+(tR h q^2)'\)
and Young's inequality give \(\|q\|_2^2\le4\|\Delta f\|_2^2\). Writing \(p=Ef\) gives \(4pq=3p^2+(tp^2)'\) with nonnegative integrated boundary term. For \(p=Pf\), \(4t^2p q=(1+t^2)p^2-(tRp^2)'\). Either yields \(\|p\|_2^2\le4\|q\|_2^2\).

  Each operation preserves polynomial upper degree by exact polynomial division at the apparent singularities. Subtracting all harmonics of degree below \(2N\) leaves the output tail unchanged. Hence the squared coefficient sums on every tail are bounded by 16 times those of \(\Delta f\) on the same tail. TailWeights freezes a nondecreasing weight past a finite cutoff and adds the successive nonnegative jumps times the corresponding tails. The result at every order \(m\ge0\) is
\[
 \|T f\|_{H^m}\le4\|f\|_{H^{m+2}},\qquad T=D,E,P.
\]
ScalarCompact and WeakHardy pass these identities to finite regularity using compactness in the lower norm. They retain the original upper bound.

* ScalarInverse through TransportSymbol. Apply these estimates to \(W-t^2\) and put \(d=DW,\ e=W/t^2,\ c=(1-W)/R\). These letters denote three local coefficient functions in this paragraph. At order \(k-2\) the fields \(d,e,c\) are small perturbations of one. Their reciprocals are constructed by geometric series. In particular \(1/2\le d,e,c\le 3/2\), and \(1/4\le F'\le3\) in the interior, also at the equator by the two-sided limit of the difference quotient. Set
\[
 \alpha=d^2/(ec),\qquad \beta=\Delta W-(2-6W)\alpha .
\]
Both are in \(H^{k-2}\) and \(R(W')^2=4W(1-W)\alpha\) including at the equator and poles.

* PrimitiveChange through Composition. The two base steps compare primitives using the positive lower derivative bound. For order one use the exact polarized Parseval identity \(\|u\|_1^2=\|u\|_0^2+\int R(u')^2\,dq\). LowMultiplier gives the mixed product bound \(H^m\times H^{m+4}\to H^m\) on fields with convergent expansions, by a weighted Schur estimate. This suffices below the algebra threshold. The identity
\[
 \Delta(f\circ F)=(\Delta f\circ F)\alpha + (Df\circ F)\beta
\]
now gives an induction from \(m\) to \(m+2\) for the norm of \(f\circ F\) on smooth tests. The constant depends only on order and the actual map, multiplying the norm of \(f\) at the same order. Uniform convergence of the classical expansions of the tests in the low multiplier step follows qualitatively from audit/labels.md, with no test-dependent constants in the resulting bound. Passing to Legendre limits proves bounded pullback on all \(H^k\) data.

* InverseHeights through InverseComposition. There is no independent \(H^k\) requirement on \(G\). For a smooth test put \(Q=Df/d\). Then
\[
 (f\circ G)'(t)=2t\,Q(G(t)),\qquad
 \Delta(f\circ G)=((\Delta f-Q\beta)\alpha^{-1})\circ G .
\]
The key reverse formula follows by differentiating \(R f'=R W'(Q\circ G\circ F)\) on the open meridian and using \(RW'F'=2 F R(F)\alpha\). The argument never assumes a second derivative of \(G\). All slopes used in the spectral integrations by parts extend continuously to the poles. The slope lower bound for \(G\) follows from differentiating the inverse identity and the upper bound for \(F'\). The same induction gives the reverse bounded pullback. The transformed Laplacian belongs qualitatively to \(H^{k-2}\) in the known chart before pullback, so the induction applies to its classical expansion too.

* ActingMaps, TransportEquivalence and HeightData construct both linear maps by the actual composed moments. They are inverse by the pointwise identity on the closed interval and uniqueness of the continuous spectral representative. HeightSolutions inserts this equivalence into each trial cap, with both curl slots subsequently constructed by the earlier proof. The operator placeholders in the input cap are immaterial.

## Remaining inputs

Heights includes the geometric trial cut formulas and their bounds, the scalar metric estimate and joint continuity, genuine chart and drift regularity, recording of the trial azimuthal field, the measured inverse square and the ray limits. The synthetic geometry of spacetime caps and estimates supplying these hypotheses are not inferred. The physical endpoint has two separate witnesses as in the manuscript.

Lean 4.37.1 accepted the 33 modules. The declaration audit checked 2,142 declarations including 1,440 proof constants, with only propext, Classical.choice and Quot.sound. Kernel replay accepted 131 modules in the local Vacuum.Fixed tree. Logs are [the axiom inventory](../../verification/records/heights-audit.txt) and [the replay log](../../verification/records/heights-replay.txt).
