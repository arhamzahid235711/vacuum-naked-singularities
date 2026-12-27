# GC-015. Uniform Cartesian core for the RSR reference

**Claim.** For the time-reversed SR self-similar interior there are Cartesian coordinates \(Y=(Y^0,\mathbf Y)\) through the regular timelike region \(|\mathbf Y|/Y^0\le .80\) which coincide with
\[
 Y=(v+u,(v-u)\omega)
\]
for \(|\mathbf Y|/Y^0\ge .65\) on the regular overlap, where \((u,v,\omega)\) are the reflected affine coordinates of GC-011. On every fixed-ratio shell in this region the metric has scaled \(C^3\) distance \(O(e)\) from Minkowski and scaled curvature and one covariant derivative \(O(e)\). One can use any prescribed larger finite order by taking the reserve in SR large first. Here \(e\to0\) with the SR smallness parameter, uniformly over all shells. These estimates also hold in a slightly larger core region, say through ratio \(.82\). They require no uniform smallness of the unrenormalized lapse near the past light cone.

**Sources.** Shlapentokh-Rothman, arXiv:2204.09891, Proposition 17.1, Lemmas 17.2–17.4, (617)–(622), with the preliminary interior bounds of Lemma 16.1 and the angular coordinate choice of §18. The following gives the quantitative argument, including the constants in the elliptic step, since mere smoothness in an unspecified chart would not suffice. The spacetime equation is restricted to the normalized slice corresponding to \(\xi^0=-1\) in SR. Some occurrences of \(\xi^0=0\) in the prose preceding (620) cannot be literal.

## 1. A uniform timelike chart before using the elliptic equation

Write
\[
 t=-(u_{\rm old}+v_{\rm old}),\qquad R=v_{\rm old}-u_{\rm old},\qquad
 \mathbf x=R\omega_{\rm old},\quad z=\mathbf x/t .
\]
Use the original angular labels of SR §17 here, before the small angular diffeomorphism in §18. Do not extend a general nonrotational angular change as a Cartesian coordinate system through the origin. In these coordinates the components of the metric are homogeneous of degree zero by exact self-similarity. On \(|z|<.95,\ t=1\),
\[
 \|g-\eta_{\rm M}\|_{W^{1,\infty}}\le C e
\]
including the time derivative by homogeneity. Only this fixed timelike subregion of Lemma 17.2 is used. Indeed near \(R=0\), Proposition 17.1 at \(u_{\rm old}=-1\), followed by a bounded dilation, gives \(\gamma-R^2q=O(e R^3)\) in round components, \(b_A=O(eR^2)\) and \(\Omega-1=O(eR)\), with the same bounds after angular differentiations and a loss of one \(R\) for one radial derivative. For the two-sphere tensors the norms in (575) use the physical sphere metric. Conversion to round components gains a factor \(R\) per covector index. Equivalence of those metrics after removing \(R^2\) follows already from the undifferentiated bound there. In Cartesian components a factor \(d\omega\) costs \(1/R\), hence the metric difference is \(O(eR)\) and its first derivatives \(O(e)\). Extending it by zero at the axis gives the stated Lipschitz estimate. At ratios bounded away from zero and one the same estimate and the finite higher-order bounds follow directly from the regular part of Lemma 16.1 and the metric equations. For the raw family the seed bound is the direct normalization in GC-017 (1). In the optional conformally normalized case one may use \(\epsilon\|(T_{\rm low},T_{\rm high})\|_{H^{N_1-3}}\lesssim\|z_{\rm seed}\|_{H^{N_1}}\lesssim\epsilon\) from SR Proposition 18.1. All fixed constants may depend on the prescribed derivative count and the angular profile parameters.

## 2. Quantitative homogeneous wave coordinates

For clarity use \(p=12\), or any fixed \(p>6\). Seek homogeneous degree-one wave functions \(y^\alpha=t f^\alpha(z)\) on \(|z|<.94\), with boundary values \((1,z)\) for \(f\). For any degree-one scalar \(t f(z)\) the second derivatives are
\[
 \partial_{ij}(tf)=t^{-1} f_{ij},\qquad
 \partial_{ti}(tf)=-t^{-1} z_j f_{ij},\qquad
 \partial_{tt}(tf)=t^{-1} z_i z_j f_{ij}.
\]
Thus the reduced wave operator has principal matrix
\[
 A^{ij}=g^{ij}-g^{0i}z_j-g^{0j}z_i+g^{00}z_i z_j,\qquad
 A_*^{ij}=\delta^{ij}-z_i z_j
\]
and lower coefficients \(O_{L^\infty}(e)\), since the Christoffel symbols at \(t=1\) have that bound. The matrix \(A_*\) is uniformly positive on the fixed ball, and \(A-A_*=O_{L^\infty}(e)\). The Dirichlet inverse of \(A_*^{ij}\partial_{ij}\) from \(L^p\) to \(W^{2,p}\cap W^{1,p}_0\) is bounded by classical uniformly elliptic Dirichlet theory on a smooth ball. In this norm the operator perturbation is \(O(e)\), so the inverse persists by a Neumann series. The error of \((1,z)\) is \(O_{L^p}(e)\). Consequently
\[
 \|f-(1,z)\|_{W^{2,p}(B_{.94})}\le C e .
\]
Sobolev gives a \(C^1\)-small change of coordinates, and the rays are mapped by \(z\mapsto Z=\mathbf f/f^0\), a near-identity bi-Lipschitz map on the ball covering \(B_{.92}\). The inverse is \(W^{2,p}\) with norm of its deviation bounded by \(Ce\), by differentiating the inverse identity and using the bounded Jacobians. This proves the estimates of SR Lemma 17.3 used here with fixed domains. On any fixed closed subannulus away from the old axis the functions are \(O(e)\)-close in the corresponding higher orders by ordinary interior elliptic estimates with the regular coefficients already controlled there.

## 3. Quantitative removal of the axis singularity

Let \(G(Z)\) be the wave-coordinate metric components. They are independent of \(y^0\) at fixed \(Z=\mathbf y/y^0\) by homogeneity. The preceding inverse bounds and the original Lipschitz estimate imply
\[
 \|G-\eta_{\rm M}\|_{W^{1,p}(B_{.92})}\le C e.
\]
The axis now corresponds to one point \(Z_a=\mathbf f(0)/f^0(0)\), which need not be the origin. On its complement the vacuum equation in wave coordinates gives
\[
 A^{ij}(G,Z)\partial_{ij}G
 =F(G,Z,\partial G),\qquad
 \|F\|_{L^{p/2}}\le C e.                                        \tag{1}
\]
The principal matrix is as above using \(G^{-1}\) and \(Z\). In fact for a degree-zero function the reduced second derivatives contribute the additional first-order term \(2(G^{00}Z_i-G^{0i})\partial_i G\) at \(y^0=1\). All other terms on the right are quadratic in first derivatives with smooth bounded coefficients. This gives the displayed bound by Hölder. Also \(\|A-A_*\|_{W^{1,p}}\le Ce\) on this ball.

Equation (1) holds weakly through the missing point. Write the left side as \(\partial_i(A^{ij}\partial_jG)-(\partial_i A^{ij})\partial_jG\) and test off a ball of radius \(\delta\) around \(Z_a\). The cutoff derivative costs at most \(C\delta^{2-3/p}\|\partial G\|_{L^p}\), which tends to zero. The other terms converge by integrability. This is the normalized version of SR (621)–(622).

For a quantitative strong estimate choose a smooth cutoff \(\chi\) supported in \(B_{.92}\), equal to one on \(B_{.89}\). For \(H=\chi(G-\eta_{\rm M})\) the right side of \(A^{ij}\partial_{ij}H=F_\chi\) is \(O(e)\) in \(L^{p/2}\), including the cutoff terms. Use the same Dirichlet inverse perturbation as before at exponent \(p/2\) to solve this equation for \(H_0\) with zero boundary and \(W^{2,p/2}\) norm \(O(e)\). To identify the weak and strong solutions, set \(X=H-H_0\in W^{1,p}_0\). In dimension three the weight
\[
 \rho=(1-|Z|^2)^{-2}
 \quad\text{satisfies}\quad \partial_i(\rho A_*^{ij})=0.
\]
Consequently \(\|\partial_i(\rho A^{ij})\|_{L^p}\le Ce\). Multiply the weak equation by \(\rho\) and use \(X\) as test function by density. Ellipticity and Sobolev give
\[
 c\|\partial X\|_2^2
 \le C e \|\partial X\|_2\,\|X\|_{2p/(p-2)}
 \le C'e\|\partial X\|_2^2 .
\]
Thus \(X=0\). We obtain \(\|G-\eta_{\rm M}\|_{W^{2,p/2}(B_{.89})}\le Ce\). Since \(p/2>3\), this controls \(C^{1,\alpha}\) for some fixed \(\alpha>0\). Schauder estimates in (1), first with these coefficients and then after differentiation on nested balls, yield for every prescribed finite \(J\)
\[
 \|G-\eta_{\rm M}\|_{C^J(B_{.86})}\le C_J e .
\]
At each step the right side vanishes at the constant flat solution, so the estimates retain the small factor. The ball radii are fixed and all time derivatives at scale one are recovered by degree-zero homogeneity. This also shows classical vacuum through the axis by continuity.

## 4. Compatibility with the affine chart

For the raw family there is no change in angular labels. In the optional normalized case, on the regular overlap \(0.42\le |\mathbf x|/t\le .84\) the SR angle change to the glued gauge is \(O(e)\)-close to the identity to the required orders, by the \(H^{N_1}\) estimate in SR Proposition 18.1 and the definition of induced coordinates. It is independent of \(u_{\rm old},v_{\rm old}\). The reflected affine coordinates of GC-011 obey \(v=-u_{\rm old},\ u=-v I,\ I-\lambda=O(e)\) with all required scaled derivatives on this interval, by the differentiated integral and the bounds of GC-011, where \(\lambda=v_{\rm old}/v\) stays away from zero and the axis. Thus \((v+u,(v-u)\omega)\) differs by \(O(e)\) in the corresponding scaled classical norms from the original \((t,\mathbf x)\), and hence from the wave coordinates on this band.

Use the wave chart inside and interpolate to the affine Cartesian expression by a smooth function of \(|\mathbf y|/y^0\) vanishing up to \(.49\) and equal to one from \(.62\) onwards. This interpolation is a smooth homogeneous coordinate change \(O(e)\)-close to the identity through \(J+1\) derivatives in scale units, including the inverse, taking the derivative reserve one larger above. The direction map is injective by closeness in \(C^1\) to the identity on a convex ball, and coverage of a smaller ball follows from that same margin and continuity. The resulting \(Y\) agrees with the desired affine Cartesian coordinates throughout \(.65\le |\mathbf Y|/Y^0\le .82\) with room at both ends. The scaled metric estimate follows by the tensor change of coordinates, and the curvature conclusions follow by differentiation. This gives a regular core chart eligible for the reference in MS-3, independently of the coordinate choices used to construct the approximating timelike caps.

