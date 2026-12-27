# UE-011. Additional independent checks on coefficient loss and restart

Agent 1, 2026-12-27. These calculations supplement UE-010. They use the orders and the \(p<6\) statement in the main manuscript throughout.

## 1. Boost weights by direct Minkowski differentiation

Write \(r=v-u\), \(N=(1,-\omega)\), \(L=(1,\omega)\), \(m=(0,e_1+i e_2)\), with \(e_1,e_2\) the orthonormal vectors perpendicular to \(\omega\) in the Cartesian spatial tangent space. Let \(Z_a=(a\cdot x)\partial_t+t\,a\cdot\partial_x\) for a fixed spatial vector a, \(\alpha=a\cdot\omega\), \(a_T=a-\alpha\omega\). Its infinitesimal action on the polar basis is the change of the pushed vector measured in the destination basis. Direct differentiation gives
\[
 dZ_a N-Z_a[N]=-\alpha N+(2v/r)a_T,\qquad
 dZ_a L-Z_a[L]= \alpha L-(2u/r)a_T .
\]
Here a spatial vector on the right has zero time component. Consequently the spin action \(p\mapsto A p+B q,\ q\mapsto C p-A q\) has
\[
  2\operatorname{Re} A=-\alpha,\qquad B=(v/r)a\cdot m,\qquad
  C=-(u/r)a\cdot\bar m .
\]
For rotations \(B=C=\operatorname{Re} A=0\), and for scaling the spin matrix vanishes, while the equation bundle acquires weight \(\sigma=1\).

Denote the row index by \(r'=0,1\) on inputs, \(r_0=0,1\) on outputs, corresponding to \(F(\bar q),-F(\bar p)\). For a single infinitesimal action the equation rows are transformed by
\[
\begin{aligned}
 F_{0h}&\mapsto (Z+\sigma+(3-2h)A-\bar A) F_{0h}
 +(3-h)B F_{0,h+1}+h C F_{0,h-1}-\bar C F_{1h},\\
 F_{1h}&\mapsto (Z+\sigma+(3-2h)A+\bar A) F_{1h}
 +(3-h)B F_{1,h+1}+h C F_{1,h-1}-\bar B F_{0h}.
\end{aligned}
\]
These formulas distinguish the sign and the order of the two primed slots. For any word, each term written as a scalar conormal word on an input \(F_{r'j}\) times a coefficient in the output \(F_{r_0h}\) has coefficient vanishing to order at least
\[
 (h-j)_+ + (r'-r_0)_+ .
\]
Indeed every increase of the unprimed count and every decrease of the row index costs a factor u. The scalar fields preserve all such powers. For the curvature action itself the bound is \((h-j)_+\), using the same proof with four unprimed indices. Thus a \(W_0\) term in the principal perturbation into either equation of index h gains \(u^h\). On the input side of the commutator, \(L-\partial_v\) and \(m-m^\circ\) are conormal and preserve that vanishing. There is no perturbation of N.

For the exceptional source \(F_{11}=NP\), the only unweighted off-diagonal destination is \(F_{10}\). A return path through any different entry has at least one u. A pure diagonal path uses \(\sigma+2\operatorname{Re} A=\partial_u Z^u\), so
\[
 (Z+\partial_uZ^u)NP=N(ZP)-(\partial_u Z^\omega)\partial_\omega P .
\]
For a boost the angular coefficient is \(2v\,\operatorname{grad}\alpha/(v-u)^2\), smooth on the fixed shell. Thus the diagonal correction can be taken to be exactly \(Z^I P\) as in GC-011f. All leaked NP terms have at most \(|I|-1\) further derivatives. The sole unweighted leakage has the pair-zero current weight \(w^{2/3}\) in the source norm. This is enough by the identity for NP from MS-2a. The bound on the exceptional term in the other row uses \(w^{3/4}W_0\) against the controlled \(w^{2/3}W_0\), leaving \(w^{1/12}\).

## 2. Exact transformed coefficients at the first join

Use the scaled physical coordinates of (S0), let \(y=u-U^\sharp-b_0\), \(f=-U^\sharp-b_0\), and write \(\xi=\Phi(v,\omega)\) for the transported direction change. Since \(y-f=u\) identically, all new angle and x derivatives at fixed u use only old angle and v derivatives. Denote the physical frame by \(L,e,N\), and the rotated compactified frame by \(\bar L=\Omega^{-2}L,\ \bar e=\Omega^{-1} O e,\ \bar N=N\), with \(O=O(v,\omega)\) a rotation. On the whole overlap, in the order of (S12),
\[
 \bar E=\Omega^{-1}OE\, \partial_\omega\Phi,\quad
 \bar b=\Omega^{-2}(\partial_v+b\cdot\partial_\omega)\Phi,\quad
 \bar c=\Omega^{-1}Oc,\quad \bar a=\Omega^{-2}a.
\]
Screen connections satisfy
\[
 \bar P_{\bar X}=O P_{\bar X}^{\rm ph}O^\top+(\bar X O)O^\top .
\]
Here \(P_{\bar X}^{\rm ph}\) uses the same differentiating vector as on the left and the physical screen in the two paired slots. The conformal correction terms cancel in those slots because \(e_i\Omega=0\); differentiation of O has \(NO=0\). The last two formulas for \(\bar c,\bar a\) preserve the factors u exactly.

If \(m\mapsto e^{i\theta}\Omega^{-1}m\), the added trace in the transformed outgoing shape makes no contribution to its trace-free component. Thus
\[
 \bar C_{\bar m}=\Omega^{-2}e^{-2i\theta}C_{\bar m}^{\rm ph},\qquad
 Q=\bar T(\bar e_1+i\bar e_2,\bar e_1+i\bar e_2)
      =-\Omega^{-1}e^{2i\theta}B_m^{\rm ph}.
\]
In this display the first bar on \(C\) denotes the compactified coefficient. The product in GC-012 therefore satisfies
\[
 \mathcal P=-\bar C_{\bar m}Q=\Omega^{-3}P^{\rm ph},\qquad
 \bar W_2-\mathcal P=\Omega^{-3}(W_2^{\rm ph}-P^{\rm ph}).
\]
There is no derivative of the unknown incoming shear or of the rotation in this transformation. The powers of \(\Omega^{-1}\) here are used solely on the two-sided overlap near \(x=0\).

## 3. Eikonal derivatives at the two corners of a late strip

Fix \(X<1\) and write \(\Omega_X=1-X\), \(D=U(X)+f(X,\omega)+b_0\). At \(x=X\) use \(s=(y+b_0)/D\); on C use \(r=D(\lambda^\sharp-\lambda_X^\sharp)/(\partial_v\lambda^\sharp)_X\). All constants below may depend on X and the repair. The initial normalization at their common sphere gives \(\partial_s=DN,\ \partial_r=D^{-1}\partial_v\) paired to \(-2\) in the physical metric. Since D is constant along each incoming ray, \(-2\nabla_g r=DN\) on the entire incoming face by affine geodesic propagation, so
\[
 dr=D\,dv=D\Omega_X^{-2}dx.
\]
The angular variation at fixed shifted u of the initial restriction of s gives \(q=(1-s)\partial_\omega f(X,\omega)\) in \(Dds\). The eikonal equation in the compactified inverse metric fixes its last coefficient,
\[
 D\,ds=du+q\cdot d\omega+\left(-a-b\cdot q+|c+Eq|^2\right)dx.
\]
At C, \(s=0\), the equation coincides with the graph equation for \(u=-b_0-f\). At \(s=1\), the special form gives
\[
 \left.\frac{d}{dx}s(U(x),x,\omega)\right|_X
   =(-.04-a+|c|^2)/D<-.02/D .
\]
Furthermore \(\partial_u s=1/D>0\) on the initial incoming sheet. The earlier positive chart Jacobians, compactness and these strict slope inequalities therefore give \(0\le s\le1\) throughout the desired short strip. Likewise \(r=D\Omega_X^{-2}(x-X)+O_{X,j}((x-X)^2)\) lies in the Luk width after shortening the interval. A smooth coordinate-only extension across the upper endpoint can be used to check the inequalities on an open product neighborhood. The resulting region is inside the actual supplied characteristic development. No bound on the width as \(X\to1\) has been inferred.

For the initial variation of the recovered optical chart one may use the commuting fields \(N,\partial_v,\partial_\xi\) along its incoming geodesics. At C the pairing \(g(N,\partial_v)=-2\) holds, and \(g(N,\partial_\xi)=0\) on the cut. Commutation and \(g(N,N)=0\) propagate both identities along the rays. The angular Jacobi map there is the positive cut metric, so this differential has full rank through the entire compact incoming sheet. The smooth matching calculation at the end of MS-5d uses the unshifted C frame. In particular, the equation for \(NW_1\) uses \(\bar m W_0\), with \(cNW_0\) known once \(W_0\) is known on that incoming face. Its remaining unknowns close with \(s_i,c_i,P_{e_i}\) under radial transport. The \(NW_2\) row then closes with \(l\), the \(N\mu\) equation uses only \(W_2\), and the higher indices up to \(W_4\) follow in order. In the subsequent induction for \(\partial_x^j\), the transport equations for the geometry have Weyl index at most three. Thus \(\partial_x^j W_4\) is last and the other curvature equations need only the previous \(\partial_x^{j-1}W_4\). There is no circular demand on a free transverse derivative at C.

## 4. Regularity from the interior through the conformal cut

On the inner disk at \(t=1.1\), the annular interval \(5t/6\le v\le1\) satisfies \(u\ge.1\), and the cap Jacobi estimate through order 13 has room within the 151 controlled regular derivatives. Across the Cauchy join in the spacetime, the angle change is a tangential diffeomorphism on the \((x,\omega)\) variables. It can be returned to the original coordinates in a fixed x collar by a cutoff in the round exponential variables. The resulting \(C^{12}\) metric comparison needs at most 13 derivatives of this diffeomorphism. The \(C^{10}\) Weyl comparison needs at most 11. The old reserve of 80 and the band estimate (S13) suffice. The outside graph of K has \(.05<A\le .1\) within the uniform band on both sides near the edge. The cylinder conversion is a regular fixed transformation there, with \(\Theta_0/\Omega\) smooth and positive at the boundary. The all-lowered rescaled Weyl tensor is multiplied by this ratio.

For MS-5f, compute jets of the scalar gauge \(\psi\) through order 10 on K. The differentiated wave equation uses at most eight derivatives of the scalar curvature of \(G_*\), hence ten of the metric. Next compute jets of the wave map through order 10. These cost through order nine of \(\psi^2G_*\), and nine tangential derivatives of the initial differential, determined algebraically by the two unit normals and the prescribed identity. The inverse uses the same ten jets. Thus in final coordinates one has small deviations of the metric through order nine and of \(P,s,\Theta\) through order seven. For the transformed d use the tensorial pullback of \(\psi d_*\), needing just seven of \(d_*\) and eight of the map inverse. This supplies the fields and one transverse derivative in \(C^6\). None of these operations differentiates a reciprocal of the vanishing defining function at the edge.

**Conclusion.** These checks leave the stated \(p<6\) result unchanged. The only unweighted off-diagonal misplacement of \(NP\) is in a row with exactly its admissible source weight. The correction also transforms by a scalar power in the two-sided overlap. The restart and gauge calculations require no further uniform ordinary estimates through the front.
