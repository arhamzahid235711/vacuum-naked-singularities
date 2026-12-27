# GC-013. Characteristic interface, compactness and absence of a vacuum defect

**Scope.** This note verifies the interface and limiting assumptions of MS-3 for a sequence obeying the uniform MS-2 estimates and for the geometric RSR reference solution. MS-2 existence, its bootstrap and the physical selection of the sequence are separate inputs. Exact equality of smooth regularizations with RSR is nowhere assumed. Equality of punctured spatial data, and subsequently the common exterior and timelike identifications, are used for subsequential limits only. Comparisons in the timelike part are checked independently in GC-014.

## GC-013a. Spaces and estimates

Use shell units, \(1\le v\le2,\ w=|u|/v\), with slightly extended \(v\) range whenever taking derivatives. On overlapping regular angular patches let \(D\) range over \(u\partial_u,\ v\partial_v|_u,\ \partial_\omega\), including patch and bundle corrections with fixed smooth coefficients. Let \(C^j_{\rm tan}\) denote supremum norms in \((v,\omega)\) through order \(j\) on a compact cylinder, at fixed \(u\), and write \(C^j_{\rm con}\) for all conormal derivatives through order \(j\). Statements in the original coordinates on a fixed compact interval of positive scales follow by a finite cover. Fix \(m\ge 4\) and take MS-2 order \(k\ge \max(60,2m+20)\) and enough derivatives in the initial small patch and the classical collar. Such a reserve is convenient, with no assertion that it is minimal.

Use the MS-2a notation \(N=\partial_u,\ L=\partial_v+b\partial_\omega+a\partial_u,\ e_i=E_i\partial_\omega+c_i\partial_u\) with the parallel frame, spin coefficients, and \(\mathcal P=C_{\bar m}B_m\). We use a calligraphic letter to avoid collision with the screen connection \(P_{Xij}\). Take the orientation of the screen from the original spatial face as in (G7). Put
\[
 \mathcal T=(E,b,c,a,h_i,h_L,P_{Xij},l_{ij},l_{Li},
               \operatorname{tr} n,W_2-\mathcal P,W_3,W_4).
\]
The directions \(X\) are \(e_1,e_2,L\), with \(N\) unnecessary by parallelism. On each full shell the regular entries of (9) differ from the model by \(O(\epsilon)\) in \(C^{m+5}_{\rm con}\), with \(a/u,c_i/u\) and \(w^{-3/4} C_L\) bounded that way on either punctured side. The transverse shear \(\widehat n\) costs \(C\epsilon w^{-1/6}\). The trace \(\operatorname{tr}n\) minus its model value is uniformly \(O(\epsilon)\), using the traced equation as in UE-002, step 1. We use the following lower-order consequences of (7)–(9) in MS-2d together with the recovered geometry.
\[
\begin{split}
 |D^{\le m+4}W_0|&\le C\epsilon w^{-7/6},&
 \|w^{2/3} D^{\le m+4}W_0\|_{L^\infty_v L^2_u L^\infty_\omega}&\le C\epsilon,\\
 |D^{\le m+4}(W_1,W_2,W_3,W_4)|&\le C\epsilon w^{-1/6}.
\end{split}                                                      \tag{1}
\]
The mixed bound on \(W_0\) is independent of the pointwise bound, whose squared endpoint is logarithmically divergent. It follows from the shell integral and ordinary Sobolev in the three tangential variables at fixed \(u/v\), with a dyadic Sobolev estimate in \(u\partial_u\) giving the displayed pointwise bound. The other bounds are (8) and MS-2g. They are stated initially at the weaker power for all four regular curvature components. The zero-order size is denoted by \(\epsilon\) here and can be any sufficiently small fixed upper bound after rescaling, including a small positive power of the RSR parameter. Derivative constants and the allowed smallness can depend on \(k\).

In particular for the regular entries of \(\mathcal T\), and with the corrected \(W_2-\mathcal P\) in place of \(W_2\), the equations imply
\[
 |D^{\le m+2}N\mathcal T|\le C(1+\epsilon w^{-1/3}).              \tag{2}
\]
To verify (2), the frame coefficients use \(N X^\mu=-h_X\delta^\mu_u-n_{Xi}e_i^\mu\). Only \(N\widehat n\) would involve the unpaired extreme and it has been left out. The trace uses \(N\operatorname{tr}n=-|n|^2\). All the remaining connection entries use curvature of index at least one and a product of at most two connections, by (G2). In the second Bianchi row at \(h=1\), substitute \(-C_{\bar m} W_0=N\mathcal P-(N C_{\bar m})B_m+\operatorname{tr}n\,\mathcal P\) and \(N C_{\bar m}\) from (3) of MS-2a. The remaining terms are conormal differentiations of \(W_1\), connection times regular curvature, and products with at most two singular factors. For example \(N C_{\bar m}\) has an \(n l\) term, with \(l\) bounded and only \(n\) singular. In the second rows at \(h=2,3\) the same count uses derivatives of \(W_2,W_3\), with no \(W_0\). Differentiation by \(D\) preserves these powers. For \(N D^I\mathcal T\) the same estimate follows from \([N,u\partial_u]=N\).

Consequences are as follows.

1. On either side \(\mathcal T\) has a trace in \(C_{\rm tan}^{m+2}\) and is bounded in \(C^{0,2/3}_u C_{\rm tan}^{m+2}\), including the endpoint, by integration of (2). At points with \(w\) fixed away from zero the entries are uniformly small after model subtraction. Derivatives containing \(u\partial_u\) have zero trace, since they contain \(u\) times terms in (2). Integrating the equation from the outer region also gives \(W_2-\mathcal P,W_3,W_4=O(\epsilon)\) through these orders, since their sources have no constant term.
2. For each smooth approximant the two traces coincide. For limits taken separately on the two punctured sides, compare \(\mathcal T\) at \(u=+\delta\) and \(-\delta\) at fixed tangential arguments. The cost is \(C\delta^{2/3}\) uniformly. Take the subsequence limit there, then \(\delta\downarrow0\). This proves a common trace including tangential derivatives. The same argument yields convergence on the full closed interval in \(C^{0,\beta}_u C^{m+1}_{\rm tan}\) for any \(\beta<2/3\). For the RSR solution the common traces follow separately from GC-011, including its intrinsic identity (12). No claim of this kind for the transverse shear is required or made at this step.
3. The frame coefficients \((E,b,c,a)\) have the better bound \(C^{0,5/6}_u C^{m+2}_{\rm tan}\) directly from their \(N\) equations. In particular \(c_i(0)=a(0)=0\). The identities \(N c_i=-h_i-n_{ij}c_j,\ Na=-h_L-n_{Li}c_i\) and \(n_{Li}=-2h_i\) give common traces of \(c_i/u,a/u\), respectively \(-h_i|_0,-h_L|_0\), by integration and division by \(u\). The terms \(c_j n_{ij}\) vanish at least as \(|u|^{5/6}\). These claims also hold for the tangential derivatives.

For the compactness extraction here it suffices that the approximants are defined on all fixed positive compact scale intervals for sufficiently small core scale, with uniform conormal control as above, the \(H^{k+1}\) bounds for \(f,z\), and the regular cap controls of MS-2. Off \(u=0\) and in the regular compact sets these give ordinary finite-order compactness by Sobolev and Arzelà–Ascoli. The \(f,z\) estimates on the three-dimensional cylinders give classical compactness at lower order. In the timelike charts take transitions on strictly smaller overlaps and differentiate their geodesic and frame ODEs, with a finite reserve of the regular curvature derivatives, or use
\[
 \partial_{ij}\Phi^\alpha
 =(\partial_c\Phi^\alpha)\Gamma_{ij}^c
   -\widetilde\Gamma^\alpha_{\beta\gamma}
        (\partial_i\Phi^\beta)(\partial_j\Phi^\gamma)
\]
for transitions between two already controlled regular charts. Uniform inverse bounds exclude collapse on these smaller overlaps. The comparison only needs \(C^3\) metric control there with a first derivative of curvature, hence one extra regular order for compactness suffices. Coordinate closeness and the fixed overlapping parameter domains in MS-2 permit a countable exhaustion and diagonal subsequence. If \(f,z\) move the outer face, take convergence there in the unshifted coordinates and first use smaller common cylinders near the front. This argument assumes the uniform estimates and the existence of the approximant charts. No hyperbolic estimate for singular data is implicit in the compactness step.


## GC-013b. Uniform margin for the extreme curvature at lower orders

An improved estimate prevents concentration at the endpoint weight in the comparison argument. It uses only one more lower-order conormal derivative on \(W_1\), the lower geometry estimates, and initial bounds in the first regular patch, or alternatively availability on all positive scales. It is valid for the MS-2 regularizations and for punctured-side limits with the individual scale bounds. There is no need to deduce it from a small bound on the trace of \(W_0\).

Fix any constant \(0<\delta<1/6\), e.g. \(\delta=1/24\). With the smallness threshold depending on \(\delta,m\), in shell units
\[
 |D^{\le m+2}W_0|\le C_\delta\epsilon w^{-1-\delta}.             \tag{3}
\]
To prove this on successive scales, work in physical scale coordinates and set \(Z=v^2W_0,\ X=v L,\ r_*=v-u\). The first Bianchi equation at \(h=0\) is
\[
 LW_0=(4A_L-C_m)W_0+
      m W_1+(4B_L-2A_m)W_1-3B_mW_2 ,
\]
where \(m\) in the right side denotes the complex screen vector. In the model \(A_L=0,\ C_m=1/r_*\). On \(0<w\le\rho\), with a small fixed \(\rho\), this gives
\[
 X Z=(2-v/r_*+O_{m+2}(\epsilon)) Z
           +O_{m+2}(\epsilon w^{-1/3}),\qquad
 X\log w=-1+O_{m+2}(\epsilon).
\]
Here \(O_j\) includes all dimensionless conormal derivatives through order \(j\). Indeed \(v m=v E^A\partial_A+v(c/u)u\partial_u\), and both coefficients are bounded. The \(W_1\) term costs one such extra derivative, and the only product of two weakly singular fields is bounded by the displayed \(w^{-1/3}\) power. Also
\[
 X=v\partial_v+ v b^A\partial_A+ v(a/u)\,u\partial_u
\]
has small drift and small radial perturbation. Upon commuting \(D\), the top-order commutators are bounded by \(C_m\epsilon\sum |D^I Z|\) through the same order, since the two scale fields commute and the angular terms have small coefficients. This assertion can be read in the spin bundle of the round sphere, using the fixed connection \(\nabla^q\) for angular differentiations. The difference from local derivatives in a smooth dyad contributes only bounded coefficients times the small drift, and angular curvature commutators multiply that drift. This avoids changes of constants each time a long characteristic leaves an angular chart.

The nonconstant part of \(2-v/r_*=2-1/(1-u/v)\) and all its positive-order derivatives cost \(C_m\rho\). Use \(s=\log v\) on \(X\)-characteristics. The norm \(Y\) of the commuted collection obeys the upper derivative inequality
\[
 Y'\le (1+C_m(\rho+\epsilon))Y+C_m\epsilon w^{-1/3}.
\]
Choose \(\rho\), then \(\epsilon\), so small that \((1+\delta)(1-C_m\epsilon)>1+C_m(\rho+\epsilon)+\delta/3\). Multiplication by \(w^{1+\delta}\) gives a strict damping \(\delta/3\) and a source bounded by \(C_m\epsilon\). Follow the characteristic backwards to \(w=\rho\) or to the first regular scale. In the former case one uses the ordinary bounds at the fixed ratio. In the latter the smooth normalized first patch of MS-2 gives \(Y=O(\epsilon)\) uniformly. For the first patch it suffices that \(w^{1+\delta}Y=O(\epsilon)\) there. In a limit defined down to every positive scale the first alternative necessarily occurs for each \(w>0\), because \(X\log w\le-1/2\) and the other variables range in a compact angular manifold. This proves (3) with one constant for all scales.

Consequently for all \(j\le m+2\)
\[
 \|w^{2/3}D^jW_0\|_{L^\infty_v L^2_u L^\infty_\omega(w<\eta)}
   \le C\epsilon\,\eta^{1/6-\delta}.                            \tag{4}
\]
The other weighted \(L^2\) margins follow directly from (1). For \(w^{-1/4}W_2\) the exponent on the square is at worst \(-1/2-1/3=-5/6\). Thus all the weighted norms in (U2) converge strongly on fixed compact positive scale intervals for a subsequence converging classically off the front. The same is true with \(D^j\) at these lower orders. Endpoint control at the highest commuted order is not asserted.

One may also bound \(\widehat n\) by \(C_\delta\epsilon w^{-\delta}\) through slightly fewer derivatives, integrating \(N\widehat n\) from a fixed nonzero cut on its own side using (3) and the bounded trace coefficient. This improvement is optional. Neither it nor (3) gives an unweighted integral of \(W_0\) through the front.

## GC-013c. Distributional vacuum and nonlinear limits

We specify the junction at the level of the metric, the curvature and the first-order equations. All statements are local on positive scale intervals. Limits are in the common strictly interior coordinates first, using (1)–(4) to pass through the layer. A scalar coefficient with conormal bound \(Cw^{-\alpha}\) converges strongly after subsequence extraction in \(L^p_u C^m_{\rm tan}\) whenever \(p\alpha<1\). This follows by deleting \(|u|<\eta\), whose norm costs \(C\eta^{1/p-\alpha}\), and then using uniform convergence on the remainder. The observation applies to products too whenever the sums of their powers obey the same criterion. On nonrectangular patches apply it on smaller common cylinders and use the regular region for the remainder.

### Metric, connection and Ricci tensor

The frame and inverse frame converge uniformly and with their \(N\) derivatives strongly in \(L^p_u C^m_{\rm tan}\), \(1\le p<6\). For the frame derivatives use (G2) and the \(w^{-1/6}\) bound on \(n\). Invertibility is uniform from the smallness hypothesis. The metric and its inverse have the same convergence, including \(C_u^{0,\beta}C^m_{\rm tan}\) for every \(\beta<5/6\). These assertions include convergence of tangential first derivatives in the indicated mixed \(L^p\) after using the derivative reserve. The coordinate Christoffel symbols, the frame connection coefficients, and their lower tangential derivatives therefore converge in \(L^p_u C^{m-1}_{\rm tan}\) for every \(p<6\).

Use the coordinate identity
\[
 R^\alpha{}_{\beta\gamma\delta}
  =\partial_\gamma\Gamma^\alpha_{\delta\beta}
   -\partial_\delta\Gamma^\alpha_{\gamma\beta}
   +\Gamma^\alpha_{\gamma\nu}\Gamma^\nu_{\delta\beta}
   -\Gamma^\alpha_{\delta\nu}\Gamma^\nu_{\gamma\beta}.
\]
The derivative terms converge distributionally, indeed in \(W^{-1,p}_{\rm loc}\) for \(1<p<6\), and the products converge strongly in \(L^q_{\rm loc}\) for \(1\le q<3\). Thus the distributional Ricci tensor of the metric limit vanishes exactly by contraction of the mixed-index formula. The same conclusion for the scalar and Einstein tensors follows by integration by parts for a metric or inverse metric multiplier: its derivative is strongly \(L^p\) for some \(p>2\), so the product with the differentiated primitive converges in the sense just described. No effective stress tensor, surface matter or quadratic concentration of first derivatives is possible. This uses strong convergence and the common metric trace. Uniform convergence alone would not suffice.

### Curvature as a normal derivative and passage of the spin equations

The components \(W_h\), \(h\ge1\), converge strongly in \(L^p_u C^m_{\rm tan}\) for \(p<6\), and the regular components in \(\mathcal T\) converge continuously. The remaining component is the explicit distribution
\[
 W_0=-N B_m-(\operatorname{tr}n)B_m.                           \tag{5}
\]
This is the trace-free Sachs equation and also the limit of the corresponding contracted coordinate curvatures. To justify the contraction, multiply the mixed-index formula by products of frame and metric components and integrate a single derivative by parts. The differentiated multipliers have strong \(L^p\) convergence for \(p>2\). Equivalently use the frame equations, whose basis transformations have the same convergence. The defining formula (5) determines the entire distribution, including what a punctured-side formula for \(W_0\) would miss.

For an explicit product rule useful in the Bianchi equations, if \(A\) converges continuously and \(N A\) strongly in \(L^p_u C^{m-1}_{\rm tan}\) for some \(p\ge2\), define
\[
 A W_0=-N(A B_m)+(N A)B_m-A(\operatorname{tr}n)B_m.              \tag{6}
\]
Every term on the right is the distributional limit of the smooth expressions, since \(B_m\to B_{m,\infty}\) strongly in \(L^2\). This gives the required products without multiplying an arbitrary distribution by a rough function. The same argument at one lower tangential order covers differentiated tests.

All zeroth-order factors of \(W_0\) in (1) of MS-2a are regular coefficients \(A_L,A_{\bar m},C_m,C_{\bar m},C_L\) in spin notation. Their \(N\) derivatives are covered by (2), hence converge strongly in \(L^p\) for \(p<3\), in particular \(p=2\). The term \(C_L W_0\) is even integrable directly. The products with the other curvature fields involve at most two \(w^{-1/6}\) factors and converge strongly in \(L^1\) or better. There is no singular \(B_m W_0\) product in those equations.

For the principal terms \(L W_0,\bar m W_0\), write a coordinate vector \(X\) acting on \(W_0\) as
\[
 X W_0=\partial_\nu(X^\nu W_0)-(\partial_\nu X^\nu)W_0.
\]
The coefficients \(X^\nu\) satisfy (6). For \(X=L,\bar m\), the coordinate divergence contains only angular derivatives of \(b,E\) and \(N a,N c_i\). These are continuous at the front by GC-013a. Their \(N\) derivatives also satisfy the rule. Specifically,
\[
 N^2 c_i=-N h_i-(N n_{ij})c_j-n_{ij}N c_j,\qquad
 N^2 a=-N h_L-(N n_{Li})c_i-n_{Li}N c_i.
\]
The only potentially nonintegrable factor is \(N n_{ij}\), but it is multiplied by \(c_j=O(\epsilon w)\). Thus (1) or (3) and the \(n\) transport give at worst \(C(1+w^{-1/3})\) in these products, with strong \(L^2\) convergence. Angular derivatives of \(Nb,NE\) have the frame bound already shown. This verifies the limiting meaning of all terms involving \(W_0\). The remaining first-order terms either differentiate a converging \(L^p\) function by \(N\), or are conormal differentiations of the regular curvature components with bounded coefficients and the same weak-power bounds. Hence the affine-frame Bianchi equations pass to the limit distributionally with no uncontrolled nonlinear remainder. In particular the cancellation \(N(W_2-\mathcal P)\) is a distributional identity with the integrable right side used in (2). The frame structure equations follow directly by the same strong convergence and (5).

A distinction is important here. Before timelike uniqueness, the preceding vacuum argument does not exclude a trace-free impulsive Weyl term encoded by \(N B_m\) if a different piecewise filling had a jump in the incoming shear. A null shear jump can solve the Ricci equation. No unmatched measure is added to (5) by taking the sequence limit. After the timelike identification with the RSR reference, the stronger conclusion holds: the shear is the very same continuous, parameter-dependent shear of the glued reference. In particular there is no jump contribution to (5). For the raw family use GC-017 (21), as detailed in GC-019. For an alternative reference satisfying SR §18 that result gives \(C^{1,s}\) transverse regularity in the lapse-renormalized coordinates with many tangential derivatives for some \(s>0\) depending on the fixed seed. Thus along each affine generator \(B_m\) has a common trace. If the extreme curvature is written as a normal derivative off the front, integrate by parts on the two truncated sides and take the limit. The boundary terms cancel because the primitive has the same trace. One need not infer absolute integrability of a classical second derivative from Hölder regularity alone.

### Quadratic current limits

For the low-order estimands in (U2) the strong convergence from (4) excludes even concentration of their weighted squares. The normal flux across the front for the uncommuted or lower-order corrected currents is determined by the common traces \(W_2-\mathcal P,W_3,W_4\), as in GC-011f. At the extreme end, on a tilted cutoff \(u=\pm\eta v\) the coefficient of \(|W_0|^2\) is \(O(w^{1+4/3})\), so (3) makes this term \(O(\epsilon^2 w^{1/3-2\delta})\). The other terms vanish or have the indicated common trace by their positive power margins. For the difference current with matched traces the normal boundary flux is consequently zero. Even without (3) the uncommuted argument of MS-3b remains valid on a sequence of cutoff levels by the weighted integral bound. Neither assertion requires continuity of an uncorrected curvature component of index two.

