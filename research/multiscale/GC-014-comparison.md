# GC-014. Audit and expanded proof of the limiting comparison (U1)–(U9)

**Status.** Conditional theorem for two positive-scale limits with the regularity, charts and individual small bounds of MS-2 and GC-013. It is an audit of MS-3-comparison.md as read at 01:39 UTC. The estimates below supply details and several technical qualifications to that argument. This is not a proof of the uniform MS-2 existence estimates. No equality of finite-core approximants with the singular solution is used.

## GC-014a. Causality of the punctured exterior

Fix any \(v_0<V_0\), strictly smaller than the upper optical limit of both exterior domains. Locally in this paragraph \(V_0\) denotes that common available limit, taken as \(V_b=3\) in the application. It is independent of the later joining value \(1+c_*\). In the orientation of evolution from the spatial data (physically backwards when comparing to RSR), assume
\[
 \mathscr D^+=\{0<v<v_0,\ -v\le y<f(v,\omega)\},
 \qquad u=y-f(v,\omega),\qquad N=\partial_y=\partial_u .
\]
The angular patches represent whole spheres. The initial surface is the open punctured ball \(0<|x|<2v_0\), embedded at \(y=-v,\ 2v=|x|\). There are no angular or chart boundaries in \(\mathscr D^+\). Assume the uniformly small affine bounds of MS-2 in shell units, the regular spatial collar there and \(|f|/v+|\partial_v f|+v^{-1}|\partial_\omega f|\le C\epsilon\). In particular the region extends to the spatial face by the regular collar where the singular-strip notation does not apply. There \(-u/v\) is bounded below and upper bounded, so the estimates \(|a|+|c|\le C\epsilon |u|/v\) still hold. The smallness conclusions below use one fixed threshold ensuring \(C\epsilon<1\). The chart identification \(v\) on the spatial face is part of the marking.

For every future nonzero causal tangent \(Z\), \(dv(Z)\ge0\) since \(N=-2\nabla v\) is future null. If \(dv(Z)>0\), normalize to one and write \(Z=L+\beta N+X^i e_i\), \(4\beta\ge |X|^2\). Thus
\[
 du(Z)=a+\beta+c_i X^i\ \ge a-|c|^2\ \ge C\epsilon\, u/v
 \quad (u<0).
\]
For \(dv(Z)=0\), \(Z\) is a future multiple of \(N\), and \(du(Z)\ge0\). These inequalities hold for almost every tangent of any locally Lipschitz future causal curve. With \(\alpha=C\epsilon<1\) and \(v>0\), the scalar \(u v^{-\alpha}\) is nondecreasing, including segments with \(dv=0\). This argument does not require \(v\) to be an everywhere strict parameter.

Start at \((u_p,v_p,\omega_p)\) in the open exterior above the spatial face. Throughout the past part of any such causal curve
\[
 v\le v_p<v_0,\qquad (1+C\epsilon)v\ge -u\ge (-u_p)(v/v_p)^\alpha .
\]
Thus \(v\) stays above a positive number depending on \(p\), and \(-u\) does too. Neither the missing vertex nor the front nor the removed outer sphere is a possible past escape. The remaining portion, including the face, lies in a compact subset of the domain with uniform spacelike angular metric. The function \(\tau=v+y\) vanishes on the spatial face and is strictly temporal there and throughout. In fact \(N\tau=1,\ L\tau=1+a+\partial_v f+b\partial_\omega f=1+O(\epsilon),\ e_i\tau=c_i+E_i f=O(\epsilon)\), so \(g^{-1}(d\tau,d\tau)=-1+O(\epsilon)\). The coefficients of \(E_i\) have size \(O(1/v)\). On this compact set a causal tangent normalized by \(d\tau=1\) has bounded speed in an auxiliary Riemannian metric. Therefore a past-inextendible curve has a unique limit point in the set as \(\tau\) decreases to its finite infimum. If that limit had \(\tau>0\) the curve could be extended. Its only possible past endpoint is the spatial face. This handles arbitrary causal curves, including those approaching a cut tangentially.

### Adding an honest past collar

Here is one way to check the Cauchy condition required for ordinary maximal-development uniqueness. On the face let \(r_s=|x|,\ d_s(x)=\min(r_s,2v_0-r_s)\). The uniform scaled regular collar and local Cauchy theory provide Gaussian normal coordinates \((s,x)\), with future-pointing signed distance \(s\), on a variable-width neighborhood where \(g=-ds^2+h_s\) and \(h_s\ge\tfrac14\delta\). It suffices to take width a small constant times \(d_s\). To make this explicit one may use the annular classical chart with coordinates \((\tau,(v-y)\omega)\) near the face. In a spacetime ball of radius a small fixed fraction of \(r_s\) the scaled metric and a fixed number of its derivatives are close to Minkowski by the assumed collar. For points near \(2v_0\) one may either use the slightly larger collar at \(v_0<V_0\), or restrict the normal curves to a small fraction of their distance to that boundary. The exponential map and its differential in these scaled coordinates are close to the identity by the geodesic equation and its first variation. This gives uniform local injectivity on a smaller ball. Two such short normal segments meeting at the same event must have comparable base radii and starting coordinates within \(C(|s_1|+|s_2|)\), by the uniform speed bound. Choosing the width still smaller puts them in one injectivity neighborhood. Thus the normal chart is injective on the narrowed collar, including near the puncture. On the past side use the regular local Cauchy extension, or the scaled two-sided collars if already given. The normal parametrizations on overlaps agree by local Cauchy uniqueness and the same normal marking. One can start with the Cauchy solution of the full open punctured data on a neighborhood of the face and use just a positive continuous local width if a uniform past width is not available.

Choose a smooth positive function \(b_*(x)\) with \(b_*\le d_s/16,\ |d b_*|\le1/8\), small enough that the Gaussian chart exists to both sides through \(2b_*\). For the uniform-width construction a small constant times \(r_s(2v_0-r_s)/(2v_0)\) works. More generally take a locally finite smooth positive bump sum subordinate to local width bounds, choosing each coefficient small enough to make the uniform first-derivative sum at most \(1/8\) and the value at most the chosen positive continuous bound everywhere on that bump's support. The latter can be enforced by allocating a factor \(2^{-j}\) on the \(j\)-th relatively compact support.

Attach only \(-b_*<s<0\) and use the Gaussian chart through \(s=0\) on its overlap with the known future region. The resulting manifold has no duplicated positive boundary at the top of the overlap, since only the strictly negative collar is added. In the negative collar any future causal curve can be parametrized by increasing \(s\) with \(|dx/ds|\le2\). Then \(s+b_*(x(s))\) increases at rate at least \(3/4\). Such a curve cannot leave through the negative graph, nor through either radial boundary before \(s=0\), by \(2b_*<d_s\) at its starting point. The same speed bound gives a limit at a finite endpoint. Hence every future-inextendible curve starting there crosses the face. Combining this with the past argument for the positive side shows that every inextendible causal curve in the extended spacetime meets the face exactly once. Monotonicity of \(s\) and of \(\tau\) on their respective sides excludes multiple crossings. The face is Cauchy. This proves the global hyperbolicity needed here without assuming spatial completeness at either radial edge.

### Exact identification only after subsequence extraction

Apply this argument to the limiting exterior and the reference exterior. In the common regular collar, local classical convergence of the spatial data away from the puncture ensures identical induced metric and second fundamental form with the same orientation. The two extended spacetimes are ordinary Cauchy developments of the same open punctured data. By uniqueness of the maximal globally hyperbolic Cauchy development they embed over this face. The classical regularity in each open exterior suffices, using a finite-order locally Sobolev Cauchy theorem if needed. The incoming affine lines at fixed \(v,\omega\) have the same initial tangent there: the restriction of \(dv\) to the spacelike tangent space is fixed, and the null condition and future sign determine its missing normal component. The field \(N=-2\nabla v\) is affinely geodesic, and \(y=-v\) fixes its initial parameter. By uniqueness for geodesics in the common development the two coordinate embeddings agree throughout \(y<\min(f_1,f_2)\), point by point along each generator. This does not invoke uniqueness for any rough characteristic data.

To identify the front graphs let \(F=f_2-f_1\). At points \(F<0\), the earlier graph \(u_1=F\) is null in metric one by continuity from the common exterior. Thus
\[
 \partial_v F=a-b^A\partial_A F-|c-E\partial_\omega F|^2
 \quad\text{at }u_1=F .
\]
At a negative angular minimum \(|\partial_v F|\le C\epsilon |F|/v\). The locally Lipschitz envelope \(A(v)=\max_\omega(-F)_+\) satisfies \(A'\le C\epsilon A/v\) almost everywhere by compactness of the sphere and the extremum derivative inequality. At its zero set this holds almost everywhere by absolute continuity. Hence \(A(v)\le C\epsilon\delta(v/\delta)^{C\epsilon}\to0\) as \(\delta\downarrow0\), since each \(f_i=O(\epsilon v)\). Interchange the indices. The graphs coincide. Parallel transport of the initial screen to each point in the common exterior agrees. The matching tilt at the front is determined by \(z_i=-e_i^0(y-f)\), since \(N(y-f)=1\) and the front screen is tangent. The trace exists by the assumed uniform frame bounds and the \(f,z\) compactness of GC-013. Consequently the full affine marking agrees, including the screen rotation convention. The common traces from the two sides in GC-013 now give (U1) with the required angular derivatives. The argument works at any \(v_0<V_0\).

## GC-014b. Audit of the annular estimate (U2)–(U3)

Here is the precise lower-order comparison with (U1) established. Work in common positive-side coordinates on \(1\le v\le 2,\ 0<w=u/v\le1/5\) after rescaling. Use \(S=L^2_{v,u,\omega}\) and \(M=L^2_v L^\infty_u L^2_\omega\) with the \(u\) supremum taken after the spherical norm. Write \(\delta\) for the component difference in the marked frames, and let \(D_A\) be the square root of the integral in (U2). The comparison uses the individual lower-order bounds (1) of GC-013 through two derivatives plus the regular coefficient and angular bounds there. Let \(G\) be the sum specified in MS-3b, including \(M(\delta(c/u),\delta(a/u)), M(w^{-3/4}\delta l_L), M(w^{1/6}\delta n)\), the \(M\) differences of the other bounded frame and connection entries, \(S(\partial_\theta\delta n,\partial_\theta\delta l)\), \(M(\partial_\theta\delta\operatorname{tr}n,\partial_\theta\delta\widehat l)\). The missing \(M(\delta\operatorname{tr}n)\) may also be included explicitly. Every term is finite by the inherited individual bounds. Here \(\widehat l\) denotes the symmetric trace-free part only.

In the estimates below \(C\) is independent of the shell, \(d=1/6,\ p=2/3\) and \(K=C(D_A+\epsilon G)\). The letter \(K\) denotes an upper bound up to fixed factors. We use repeatedly
\[
 \left\|\int_0^u H\,ds\right\|_M\le
 \|H\|_{L^2_vL^1_uL^2_\omega},\qquad
 \|A B\|_S\le M(A)\,\|B\|_{L^\infty_v L^2_u L^\infty_\omega}.
\]
The latter inequality is why the mixed \(W_0\) estimate is stated separately. Bounded-coefficient scalar or finite-dimensional Gronwall along \(N\) costs only a fixed constant.

1. Put \(n_*=-(v-u)^{-1}I\). The trace difference satisfies
\[
 N\delta\operatorname{tr} n
 =2(v-u)^{-1}\delta\operatorname{tr}n
       -((n_1-n_*)+(n_2-n_*)):\delta n.
\]
An angular derivative of the last term has \(L^2_vL^1_uL^2_\omega\) norm at most \(C\epsilon G\). For a derivative on \(\delta n\) use \(w^{-d}\in L^2_u\), and for a derivative on a coefficient use \(w^{-2d}\in L^1_u\). Starting from the equal trace and gradient gives \(M(\delta\operatorname{tr}n,\partial_\theta\delta\operatorname{tr}n)\le C\epsilon G\). From \(Nh_i\) in (G2), the curvature difference is of index one. The \(n\) times \(h\) term has a flat linear part times \(\delta h\), and the remainder costs \(C\epsilon G\) since \(h^\circ=0\). Equation (G3) for \(h_L\) similarly uses index two and \(h^2\). Consequently \(M(\delta h_i,\delta h_L)\le K\). The equations \(Nc_i=-h_i-n_{ij}c_j,\ Na=-h_L+2 h_i c_i\) then give \(M(\delta(c/u),\delta(a/u))\le K\): for instance \(c_2\delta n=O(\epsilon u)\delta n\) has \(M\) norm at most \(C\epsilon G\). The factor \(u^{-1}\) after integration just averages the source. One may integrate the flat linear \(c\) term with its bounded integrating factor before that division.

2. Contract incoming (G4) and rewrite its angular left side with the unit-round connection in the abstract frame. The unperturbed angular coefficient is \((v-u)^{-1}\). The divergence of the trace-free part on the round sphere is bounded in \(S\) by \(K\). Indeed the trace gradient has just been controlled, and the connection commutator with the identity vanishes. The perturbations of the principal angular operator cost \(C\epsilon S(\partial_\theta\delta n)\). A coefficient difference multiplying an angular derivative of \(n_2-n_*\) costs \(C\epsilon G\) by \(w^{-d}\in L^2_u\). The flat coefficient in \(hn\) multiplies only \(\delta h\), already bounded, and the remaining terms have the small factor. In the term \(c_i N n\) use \(Nn=-n^2-R_{\cdot N\cdot N}\). The contributions of the extreme curvature satisfy
\[
 \|c_1\delta W_0\|_S\le C\epsilon D_A,\qquad
 \|(\delta c/u) uW_{0,2}\|_S\le C\epsilon M(\delta(c/u)).
\]
The flat scalar \(n_*^2\) multiplies \(\delta c\), also improved. The rest uses at most two factors \(w^{-d}\) in \(S\) since \(4d<1\). Round ellipticity for the trace-free tensor \(U\) follows from
\(2\|\operatorname{div}_q U\|_2^2=\|\nabla^q U\|_2^2+2\|U\|_2^2\).
This yields \(S(\delta n,\partial_\theta\delta n)\le K\). Now \(S(w^p N\delta n)\le K\) by the transport equation. On each sphere label and \(v\), integrate backwards or forwards from a starting value averaged over \(1/8<w<1/6\) on the **positive** side. Cauchy–Schwarz on the primitive gives the loss \(w^{1/2-p}=w^{-d}\), so \(M(w^d\delta n)\le K\). No incoming shear trace has been used.

3. The remaining equations (G2) for \(E,b,P_{Xij},l_{ij}\) have linear terms in \(\delta n\), frame and connection differences, and curvature differences of indices one and two. The frame and connection coefficients with nonzero flat background multiply \(\delta n\) only after step 2 gave its \(S\) norm. Off-diagonal \(n_{Li}=-2h_i\) is regular. Subtracting and integrating from (U1) gives \(M\) bounds \(K\) by the same finite-interval Gronwall estimate. For \(l_{Li}\), its source is index three and \(-n_{Lj}l_{ji}\). Here
\[
 u^{-3/4}\int_0^u |H|\,ds\le C\|s^{-1/4}H\|_{L^2_s(0,u)}
\]
gives \(M(w^{-3/4}\delta l_L)\le K\), using the already improved regular \(h,l\) on product terms. For the symmetric trace-free part (G3) has no curvature term. Its angular derivative after flat subtraction is a bounded linear combination of \(\partial_\theta\delta\widehat n,\partial_\theta\delta\widehat l\) and products costing \(C\epsilon G\) in \(L^2_vL^1_uL^2_\omega\). Thus \(M(\partial_\theta\delta\widehat l)\le K\).

4. The outgoing equation (G4) now controls the gradient of the two remaining scalar components of \(l\). Write \(l=\widehat l+(\theta/2)I+\xi\epsilon_{\mathbb S^2}\). At flat principal order the two scalar gradients occur as \(\nabla^q\delta(\theta/2)\pm{}^*\nabla^q\delta\xi\). Their \(L^2\) cross integral is zero on the sphere by integration by parts. The derivative of the symmetric trace-free part has already been bounded. The angular principal perturbations cost \(C\epsilon G\), including the difference in frame acting on an angular derivative of the other deviation. For \(c_i Nl\) use the curvature of index two and \(n l\) in (G2), with \(\delta c,\delta n,\delta l\) already estimated. Connection differences in this equation have the \(M\) bound just obtained, and the right side has curvature of index three. Therefore \(S(\partial_\theta\delta l)\le K\). This finishes \(G\le C(D_A+\epsilon G)\) and proves (U3) after absorption.

### Algebraic errors and the limiting front

Use the principal operators of metric one. The terms from subtracting a derivative in metric two are differences of \(b,a/u,E,c/u\) times conormal derivatives of curvature in metric two. They are \(O(\epsilon D_A)\) in \(S\), with weight \(w^p\) in pair zero, by (U3), the mixed estimate above and (1) of GC-013. There is no discrepancy in \(N\). Terms of type \(\Gamma_-\) in the first rows multiply \(W_{h+2}\), and in the second rows they multiply \(W_{h+1}\). In rows above zero these indices are at least two, so multiplication of \(\delta W\) by \(\epsilon w^{-d}\) is covered by the \(w^{-1/4}\) norm. Multiplication of \(w^d\delta\Gamma_-\) by a second-solution field of size \(\epsilon w^{-d}\) costs \(\|w^{-2d}\|_2<\infty\). A term \(C_L W_0\) in pair one costs either \(M(w^{-3/4}\delta C_L)\|w^{3/4}W_{0,2}\|_{L^\infty_v L^2_u L^\infty_\omega}\) or \(C\epsilon\|w^{3/4}\delta W_0\|_S\), both admissible.

For the exceptional second equation of pair one use \(\delta(W_2-\mathcal P)\) in that pair only. The needed estimates are
\[
 \|w^{-1/4}\delta\mathcal P\|_S+
 \|\partial_\theta\delta\mathcal P\|_S+
 \|uN\delta\mathcal P\|_S \le C\epsilon D_A .
\]
For the first use \(1/2+2d<1\). For the second, the derivative of \(C_{\bar m}\) differentiates just the symmetric trace-free outgoing shape. The factor with \(\partial_\theta\delta\widehat l\) uses its \(M\) bound against \(\epsilon w^{-d}\), and \(\partial_\theta\delta n\) is bounded in \(S\). In the third use (2)–(3) of MS-2a. The \(u\delta W_0\) product is controlled in \(S\) and \(u W_{0,2}\) uses the mixed bound. Every other product has at most two singular shape factors and a small multiplier after subtraction. The terms differentiating \(\mathcal P_2\) by a difference of \(m\) operators also meet the bound, since their unweighted transverse derivative is multiplied by \(u\).

These estimates give the full \(S\) source bound \(C\epsilon D_A\) of MS-3b, with weight \(w^p\) in pair zero. The current error after pairing with difference fields is \(C\epsilon D_A^2\). In the purely algebraic current terms, divergences of \(L,N,m\) involve only bounded coefficients (in particular only the trace of \(n\)), and coefficient differences from flat are small. Derivatives of the singular multiplier act on the second fields with \(w^{-1/2}\), and on \(L,m\) acquire \(a,c=O(\epsilon w)\), so the corrected and uncorrected second fields can be interchanged in those algebraic terms with this same error by Cauchy–Schwarz. The unperturbed sign calculation then gives a negative fixed multiple of (U2). At the limiting front, (U1) and the positive power margins of GC-013 give zero transverse flux of the difference current. With only the weaker pointwise assumption and the mixed bound, on a fixed finite interval of scales there is a common sequence of cut levels \(\eta\downarrow0\) with \(\eta\int w^{4/3}|\delta W_0|^2|_{w=\eta}\,dv\,d\omega\to0\) by integrability. This alternative suffices for the integrated inequality. Thus (U2)–(U3) require no assertion of continuity of the uncorrected component \(W_2\).

## GC-014c. Timelike comparison, (U4)–(U9)

This part checks the two distinct identifications in MS-3c. It uses only the lower-order bounds in GC-013 and a regular \(C^3\) chart in the timelike part of each spacetime as in MS-2h. GC-015 supplies such a chart for the reference. Write \(q=|\mathbf Y|/Y^0\) and \(V=v\) for \(q\ge 2/3\), \(V=5Y^0/6\) for \(q\le2/3\). In particular \(V\) is continuous, piecewise smooth and nondecreasing on future causal curves. Work first up to a scale \(T\) for which the requisite regular neighborhoods of earlier points are available and spacetime two is defined up to a larger fixed multiple of \(T\) on the timelike side. The latter condition is automatic when two is the self-similar reference. The construction requires temporal room in metric two in case a matched point is slightly later in its own scale function. In the application take \(T\le 2.1<V_b=3\). Thus spacetime one also supplies strict margins for the inverse-function neighborhoods. No point in metric one later than the endpoint is used as a source of a difference estimate.

### Tube and its bounds

Take the initial cylinder \(q=3/4\) and the oriented Cartesian tetrad of MS-3c. Explicitly its timelike member is \((L+N)/2\), radial member \((L-N)/2\), and the spatial axes have components \(\omega_i,\mathring e_a\omega_i\) along the radial and screen members. The formulas define a global orientation in the fixed round frame bundle. Send out geodesics of initial tangent \(F_0-\nu F_1,\ \nu=.9\), with the parallel tetrad, labels \((\tau,\omega)\) at \(Y^0=\tau\) and affine distance \(b\). Denote these tube charts by \(\Psi_i\) in the two metrics.

On a normalized compact target shell \(q\le.70\), the flat chart
\[
 (\tau,\omega,b)\longmapsto(\tau+b,\ .75\tau\omega-\nu b\,\mathbf e_1)
\]
has a uniformly transverse inverse on the entering branch. Indeed \(g(\tau)=|\mathbf x+\nu(t-\tau)\mathbf e_1|-.75\tau\) is convex, positive at zero and at most \(-.05 t\) at \(\tau=t\). Its first zero satisfies \(\tau\ge(\nu-.70)t/(\nu+.75)\) and \(g'\le-.05\) there. The same inequalities with slightly smaller margins hold through \(q=.71\). The full segment lies in \(q\le .75\) by convexity. Restrict to the incoming branch with \(.75+\nu\omega_1\) bounded below by a slightly smaller positive margin. On compact normalized parameter sets including the full segments, the flat Jacobian is bounded above and below, and the flat map is injective there: a point has at most one earlier root with negative derivative. The actual geodesic and transport equations give \(C^1\)-small changes on this range because of the scaled \(C^3\) timelike bounds and uniform cylinder data. Their solutions remain in the \(q<.80\) chart. Local invertibility is uniform on a slightly enlarged parameter set. Injectivity on the compact sets follows by separating pairs whose parameter distance exceeds a small fixed threshold using flat injectivity and treating closer pairs by the local inverse bound. The margin in coverage and the inverse estimates give the charts needed here by a small-perturbation argument on inverse neighborhoods. Parameter sets that cover several scaled shells can be treated with uniform constants since comparable endpoints have comparable \(\tau\)'s. There are no independent choices of a branch on different shells. The matched point in spacetime two uses exactly the same three labels and affine distance.

All segments ending on a normalized slab \(R/2\le V\le R\) of metric one have \(cR\le V\le R\) along their earlier portions for a fixed \(c>0\). For the upper bound use causal monotonicity of \(V\) in that metric. In addition,
\[
 b\longmapsto |\mathbf Y|^2-\gamma^2(Y^0)^2
\]
has second derivative \(2(\nu^2-\gamma^2)+O(\epsilon)>0\) for \(\gamma=.70,.75\) along the normalized segments. The only portions before entering \(q\le .70\) lie in the annular chart, and the remaining portion through each chosen endpoint is inside the covered part of the tube. This avoids assuming transversality to the intermediate sphere \(q=.70\) at every crossing. Write \(\xi=\mathbf Y/|\mathbf Y|\) for the endpoint direction, distinct from the initial tube label \(\omega\). Near the north patch \(\xi_1>1/2\) of that sphere the entering direction has derivative \(dq/db=-(q+\nu\xi_1)/Y^0+O(\epsilon)\) in normalized units. The entire segment up to that patch lies on its annular side, and the map to the initial cylinder labels has uniformly bounded inverse Jacobian there.

### Bounds for the two identifications

Use the quantity \(\mathfrak E\) of (U4), with the annular term always on \(0<s\le1/5\) and the tube term on \(q\le .70\) in spacetime one. In physical units all norms are the normalized four-dimensional \(L^2\) curvature norms. Every estimate over a bounded number of earlier fixed-factor slabs thus costs \(C\mathfrak E\). Finiteness follows from the individual estimates and the tube Jacobian bound. Let \(\mathfrak U\) be the difference of the parallel tetrad components in tube coordinates and of the corresponding connection coefficients. On the initial cylinder these differences have \(L^2_{\tau,\omega}\) norm at most \(C\mathfrak E\). For the tetrad, invert the matrix of the three cylinder tangents and the transverse initial velocity, using the lower bound on the entering angle. For the connection, on those three tangents differentiate the fixed matrices \((\omega_i,\mathring e_a\omega_i)\) and use the annular frame connection. The fourth direction is zero by parallel transport. There is no need for a derivative of a *difference* of annular frames. All these initial terms use the \(M\) bounds from (U3) at \(s=1/7\), a fixed nonzero angularly independent ratio.

With \(T_0=F_0-\nu F_1\) in the parallel tetrad, \([\partial_b,F_i]=-\nabla_{F_i}T_0\). The evolution of the tetrad and connection is exactly (U6), since \(\nabla_{T_0}F_i=0\). Thus \(|\partial_b\mathfrak U|\le C(|\mathfrak U|+|\delta_c W|)\). Before entrance to \(q\le.70\), write \(Z\) for the difference of the matched positions in annular Cartesian coordinates and of the matrices expressing the transported tetrads in the annular Cartesian tetrads. Taking Cartesian combinations removes any ambiguity at angular patch transitions. The initial \(Z=0\), and
\[
 |\partial_b Z|\le C(|Z|+|\delta F_A|+|\delta\Gamma_A|),
 \qquad |\delta_c W|\le C(|\delta W|+\epsilon|Z|).              \tag{7}
\]
Indeed the geodesic and the change of the parallel frame are first-order equations in the annular tetrad coefficients and connections. Insert the coefficients of metric two at the same annular labels as metric one, then use the uniformly bounded first derivatives of those coefficients in a slightly enlarged regular band. Its curvature and first derivatives are \(O(\epsilon)\) there. This proves (U7) with its claimed differential order.

Square the integrated inequalities using Cauchy–Schwarz in \(b\), then integrate in all three labels and the endpoint \(b\). Prior to entrance use (7) and (U3) with the uniform four-dimensional Jacobians, and after entrance use the inner part of (U4) directly as the source of (U6). Each earlier portion has uniformly bounded parameter length and lies in a bounded number of preceding slabs. Thus
\[
 \|\mathfrak U\|_{L^2(q\le.70)}\le C\mathfrak E.
\]
There is no use of a trace at a tangential crossing in this estimate.

One more estimate is needed on endpoints \(2/3\le q\le.70\) whose preceding segments might have gone through the centre. Let \(\mathcal B_i\) be the parallel frame matrices in the tube coordinates, \(\mathcal F_i\) the annular Cartesian tetrads in Cartesian coordinates and \(\mathcal R_i\) the change of frame so the tube tetrad has Cartesian coordinate matrix \(\mathcal F_i\mathcal R_i\). Then \(d\Psi_i=\mathcal F_i\mathcal R_i\mathcal B_i^{-1}\) in this band. The change-of-frame equation is \(d\mathcal R_i=\mathcal R_i\Gamma_i^{\rm tube}-\Psi_i^*\Gamma_i^{\rm ann}\mathcal R_i\) in connection one-form notation. Subtraction and the derivative bounds for the second regular annular chart prove
\[
 |dZ|\le C\big(|Z|+|\mathfrak U|+|\delta F_A|+|\delta\Gamma_A|\big) .
\]
These equations use no derivative of a connection difference. The north-patch trace at \(q=.70\) has \(L^2_{v,\omega}\) bound \(C\mathfrak E\) by (7) and its trace transversality. On each fixed \(v\), the connected cylinder \(2/3\le q\le.70\) has the estimate
\[
 \|Z\|_2\le C\big(\|Z\|_{L^2(\text{north patch})}+\|f\|_2\big)
 \qquad\text{when }|\nabla Z|\le C_0(|Z|+f).
\]
To verify it, a violating sequence with unit \(L^2\) norm would be bounded in \(H^1\). A subsequence converges strongly in \(L^2\) and in trace \(L^2\) and weakly in \(H^1\). Weak lower semicontinuity on open subsets gives \(|\nabla Z|\le C_0 |Z|\) a.e. for the limit. It vanishes on the positive-measure tube under the zero-trace patch by the one-dimensional inequality along almost every radial line. The same argument along coordinate lines in a chain of boxes gives zero on the connected cylinder, contrary to normalization. Apply this estimate before integration in \(v\). Here \(V=v\) across the full band. Consequently \(\|Z\|_2\le C\mathfrak E\), and comparison of the second curvature at the two positions, including the change-of-frame matrices, gives
\[
 \|\delta_c W-\mathcal R_1\cdot\delta W\|_{L^2(2/3\le q\le.70)}
 \le C\epsilon\mathfrak E .
\]
The dot denotes the induced tensor representation. This proves (U5)–(U8).

### The global signed estimate

In the tube, view \(\delta_c W\) as a Weyl tensor in the first parallel tetrad. Its divergence in metric one is \(O(\epsilon|\mathfrak U|)\), since the connection difference multiplies the second curvature and the difference of the directional derivatives multiplies the first coordinate derivatives of the second curvature in its own tube chart. These latter derivatives are \(O(\epsilon)\) by the stated \(C^3\) control, Jacobi estimates and bounded changes of frame. This step requires the first derivative of curvature in the regular region, which metric closeness in \(C^3\) supplies.

The uncommuted conformal Bel–Robinson multiplier in metric one uses the common factor \(H(s)/V\) of MS-2i **including on the overlap**, with the same \(H\) as the annular current there. This equality of multipliers is needed for a small partition error. In the core \(V=5Y^0/6\) the model negative term from \(d(1/V)\) controls the squared curvature since the conformal Killing field is strictly timelike at these ratios. The \(O(\lambda)\) error from the smooth extension of \(H\) is absorbed by choosing the fixed multiplier constant \(\lambda\) small. In the part with \(V=v\) and \(q\le.70\), \(1/8<s\le1/5\) in the overlap, and the derivative of \(H\) supplies the missing null component exactly as in the curvature estimate of UE-002. Only errors \(O(\epsilon|\delta_c W|^2)+O(\epsilon|\delta_c W||\mathfrak U|)\) remain in normalized units from first-metric deformation and divergence. The coefficients of these model multipliers are computed in a near-Cartesian orthonormal frame, independently of the tetrad used in defining the tube difference.

Blend the two currents with a partition varying in \(.68<q<.69\). Their uncorrected currents differ in \(L^1\) by at most \(C\epsilon\mathfrak E^2\) on a normalized slab, by (U5), bounded smooth multiplier differences of order \(O(\epsilon)\), and the agreement of \(H/V\) there. The annular correction has the same cost by (U3) and GC-014b. Thus the partition derivative error has that bound. Conversely the combined positive bulk controls the full square of (U4) on the slab up to an error \(C\epsilon^2\mathfrak E^2\). This follows by using (U5) once more on the portions of the overlap covered by the other current. The piecewise definitions agree continuously at \(q=2/3\), so there is no internal boundary contribution from differentiating \(1/V\).

Multiply by \(V^\sigma\) with a sufficiently small fixed \(\sigma>0\). Its derivative costs at most \(C\sigma\) times the principal bulk plus the already estimated errors, by the normalized bound on \(\mathcal J(V)/V\). Integrate from a positive lower level \(t_0\) to \(R\le T\) and remove the lower cutoff. The incoming front term vanishes by GC-014b. The lower level contribution tends to zero since the individual normalized fluxes on \(V=t_0\) are bounded and there is the factor \(t_0^\sigma\). The annular bound follows directly from (1) of GC-013 and the regular core bound is pointwise on a bounded-size normalized cap. Alternatively choose lower levels by averaging. The final boundary is the union of a spacelike and a null part, both with nonnegative future flux, since the currents are sums with nonnegative coefficients of future causal currents. The integrated error below \(R\) is at most
\(C\epsilon R^\sigma\mathfrak E^2\sum_{j\ge0}2^{-j\sigma}\).
Dropping the final flux and using \(V^\sigma\ge (R/2)^\sigma\) on the top slab gives, after taking the supremum,
\[
  \mathfrak E^2\le C_\sigma\epsilon\,\mathfrak E^2 .\tag{U9}
\]
The constants can be chosen in order, first the model multipliers and \(\sigma\), then the smallness of \(\epsilon\). Consequently \(\mathfrak E=0\).

The marked annular fields agree by (U3), the tube metrics by (U5), and the two identifications agree on the overlap by (U8) and the anchor. The result is an exact isometry of the subsequential timelike limit to the corresponding reference region, in the fixed marking on the annulus. The canonical normal charts \(Z,Y\) agree wherever prescribed, by uniqueness of geodesics from the common earlier anchors with identical initial frames. The coordinates of a chosen centre point need not have the same numerical label in a different timelike gauge. The isometry is near the identity there, and the larger reference domain and tube margin permit identification on compact smaller subregions. Equality of the limit in the common annular gauge suffices for the distributional conclusions of GC-013. The argument gives no equality of the finite-scale inputs.

