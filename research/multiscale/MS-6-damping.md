# MS-6. Signed transport of the extreme curvature in the smooth repairs

**Scope.** This is a separate argument in the reversed evolution, after the MS-II estimate. It needs the exterior up to the negative side of the front, with the angular dynamics specified below. It does not require a prescribed positive-side solution, its regularity, or equality of the two interior limits. In particular it gives an independent route to excluding an impulsive Weyl tensor. It makes no improvement to the smallness threshold in the existence proof.

Write \(a_{\rm r}\) for the repair radius, \(a\) for the coefficient of \(\partial_u\) in \(L\), and \(a_{\rm sh}\) for the angular shape in GC-017. We take \(m=106,\ k=300\) as in MS. In this section \(\epsilon>0\) is the fixed twist amplitude in (5) of GC-017. The small constant \(e\) in the individual shell estimates may be **much larger** than \(\epsilon^2\). Subscripts \(\epsilon\) permit constants depending also on all fixed choices. They are independent of \(a_{\rm r}\).

## MS-6a. An estimate at all scales outside a multiple of the repair radius

Use the following inputs.

* Use the negative half of GC-011, with its spatial collar from GC-010, in the marking of GC-014a on \(0<v<3\). On every fixed-ratio shell this is a classical punctured exterior with the uniform estimates of those sections, including the outer part from \(y=-v\). At the front use \(v b=-B,\ v h_L=-2\kappa,\ v\operatorname{tr}l=2-D\) where \(D=\operatorname{div}_{g_0}B\), \(\kappa=2P_0\) is constant. Indeed \(v=r,\ u=-r I\) in GC-011 (1), the null tilt there vanishes at the front, and (8)–(10) there give \(-B,-4P_0,-\operatorname{tr}Y_0\) respectively. The trace of \(Y_0\) is \(-2+D\). Screen rotations do not change these three entries. These facts involve only a one-sided limit.
* For the reversed smooth solutions use (MS.4), the launch and collars of UE-001, the uniform MS-II bounds through \(V_b=3\), and GC-013a. We work on \(M a_{\rm r}\le v\le 2.1\), on a full two-sided strip \(|u|/v\le 1/10\), with the spatial part attached on the negative side. Take the screen orientation of (G7), starting with the positive isometry of the round screen to the spatial cut. The \(v\)-dependent units of a frame coefficient, connection and curvature are as in GC-013. In particular use \(vE,vb,c,a\), connections multiplied by \(v\), and curvature multiplied by \(v^2\).

For every \(\eta>0\) there is \(K\ge 2M\) such that on the front, for all the repairs and \(K a_{\rm r}\le v\le 2.1\),
\[
 \big\|(v b+B,\ v h_L+2\kappa,\ v\operatorname{tr}l-2+D)\big\|_
                        {C^{104}_{\log v,\omega}}<\eta .           \tag{SD1}
\]
The norm denotes suprema of the indicated jets. This is a limit with fixed seed and arbitrary prescribed accuracy.

**Proof.** A failure gives \(R_j=v_j\le2.1,\ a_{{\rm r},j}/R_j\to0\) and a failure of a jet estimate there. Rescale both solutions by \(R_j\), spatial coordinates and affine coordinates by \(R_j^{-1}\), and the metric by \(R_j^{-2}\) after pullback. Use the rescaled interval \(0<v'<6/5\), so \(R_jv'<3\). On every compact subinterval and at fixed distance from the front we have ordinary high order compactness for **both** exteriors. This includes the case \(R_j\to0\), where the given exterior may itself vary after rescaling. Use (G7) and the shell bounds on \(f,z\) for the graph coordinates, and the unshifted coordinates at the initial faces. On the front GC-013a gives compactness of the repaired traces. The same integration for \(b,h_L,\operatorname{tr}l\) applies on the given half by (G2) and GC-011 (2), since these equations use no unweighted \(W_0\) and all their singular powers are integrable with a fixed margin. Thus the limiting jets equal the traces of the limits on the negative side. These steps use at most 107 tangential orders, with the extra orders in GC-013a and GC-011 available. Take a common diagonal subsequence on compact subintervals.

By (MS.4) the two **limiting** spatial data sets coincide on the open punctured ball of radius \(12/5\) in rescaled units. For example a fixed annulus of radius \(r'>0\) there has error at most \(C e(a_{{\rm r},j}/(R_j r'))^d\), and \(R_jr'<L/2\). Classical collar convergence gives the same marking and orientation. Apply PC and GC-014a with \(v_0'=11/10\) to these limits. The every-past-curve estimate there excludes the missing point for each fixed negative-side event, the two tapered collar widths can be reduced to a common one, and the envelope argument identifies the two graphs up to \(v_0'\). The affine coordinates and the traces in question agree. The rescaled prescribed traces are exactly \((-B,-2\kappa,2-D)\) at **every** scale, giving the contradiction at \(v'=1\). No continuous dependence over a diverging number of shells has been used. \(\square\)

## MS-6b. A positive integrability margin

Assume the two inequalities of GC-017c (12)–(13), in the form
\[
 D/2-2\kappa\le-\epsilon^2/5,\qquad
 \|d\Phi_\tau^B\|_{q,\infty}\le C_\epsilon e^{\beta_*\epsilon^2\tau}
          \quad(\tau\ge0),\qquad 100\beta_*<1/100 .              \tag{SD2}
\]
For the axial shapes the first follows from
\(\epsilon^2(a_{\rm sh}^2-\int_0^\pi a_{\rm sh}^2\sin\theta\,d\theta)/4+
O_\gamma(\epsilon^3)\). On the preliminary input ball of GC-027a the error in the same scalar formula is bounded instead by \(C_\gamma(r_0+\delta_0+\epsilon)\epsilon^2\). The sign and the strict flow estimates persist by first taking the radii small for the fixed shape. The second inequality concerns the **forward** flow of \(B\). Set
\[
 t=\log v,\qquad s=u/v,\qquad w=|s|,\qquad \rho=\log w,\qquad
 \sigma=\epsilon^2/64 .
\]
Take \(\epsilon\) so small that \(\sigma<1/6\). On both punctured sides of the indicated strip,
\[
 \left|D_{\rm con}^{\le100}(v^2 W_0)\right|
                    \le C_\epsilon w^{-1+\sigma}.               \tag{SD3}
\]
Here the derivatives are \(\partial_t|_s,\partial_\rho,\nabla_q\) or the equivalent conormal derivatives of GC-013a. A fixed unitary connection is used on spin components. The value estimate alone needs only the scalar sign in (SD2).

**Proof.** Keep the real zeroth-order term in the first equation of MS-2a (1) with \(h=0\). With \(Z=s v^2 W_0\), it gives
\[
\begin{split}
 {\cal X}&=vL=\partial_t+ (a/s-1)\partial_\rho+v b^A\partial_A,\\
 {\cal X} Z&=c_* Z+F,\qquad c_*=1+a/s+v(4A_L-C_m),\\
 F&=s v^3\big(m W_1+(4B_L-2A_m)W_1-3 B_m W_2\big).             \tag{SD4}
\end{split}
\]
In this display \(m\) is the complex screen vector. Indeed \({\cal X}s=a-s\), \(2\Re A_L=h_L\) and \(2\Re C_m=\operatorname{tr}l\), also when \(l\) is nonsymmetric. In local round frames all coefficients of \({\cal X}\) and \(c_*\) are uniformly bounded with 101 conormal derivatives. This follows from GC-013a and (G1), since \(A_L,C_m\) involve regular entries. The source through 100 conormal derivatives is bounded by \(C e w^{2/3}\). In fact \(v m=vE^A\partial_A+(c/s)\partial_\rho\) uses one extra derivative of \(v^2W_1\), and the worst product \(B_mW_2\) costs \(w^{-1/3}\). Changing to the fixed unitary derivative adds a purely imaginary coefficient to \(c_*\). The bundle has fixed transitions because the initial isometry, parallel propagation, and (G7) preserve the transition rotations of the round frame.

At the front \(a/s\to-vh_L\) by (G2), since \(a=c_i=0\) there. The convergence to each solution's own trace has error \(O(w^{2/3})\) through two tangential derivatives by GC-013a. Also \(\partial_\rho(a/s)=vNa-a/s=O(w^{2/3})\) and \(\partial_\rho(vb)=O(w^{2/3})\). Thus by (SD1) the limiting real coefficient on the late, narrow strip is
\[
 1+2\kappa-4\kappa-(2-D)/2=D/2-2\kappa .
\]
More precisely, by increasing \(K\) and decreasing \(0<w_0<1/10\), on \(v\ge K a_{\rm r},\ w\le w_0\) we have
\[
 \Re c_*\le-\epsilon^2/6,\quad
 -1.1\le a/s-1\le-.9,\quad
 \|(a/s-1,vb)-(2\kappa-1,-B)\|_{C^1_{\rho,\omega}}\le\eta_* .  \tag{SD5}
\]
The last tolerance can be prescribed arbitrarily for the fixed seed. The bound on the radial velocity alone holds on the whole strip by smallness of \(v a/u\).

Let \(Y=w^{-\sigma} Z\). Its real coefficient is at most \(-\epsilon^2/8\) on (SD5), and the source is \(O_\epsilon(w^{2/3-\sigma})\). On \(M a_{\rm r}\le v\le K a_{\rm r}\) the time length is bounded by \(\log(K/M)\). At the initial face \(v=M a_{\rm r}\) the ordinary scaled bounds of UE-001 give \(Z=O_M(w)\) through 100 spatial conormal derivatives, and at \(w=w_0\) the crude estimates of GC-013a suffice. For any point follow the characteristic backwards to the first of these faces encountered. The sign of \(a/s-1\) keeps that path in the same punctured half. The early portion costs a finite Gronwall factor depending on \(K\), the late portion has an integrable exponential kernel. This proves the uniform value bound for \(Y\).

Here are details for the derivatives. In the product metric \(d\rho^2+q\) let \(U=(a/s-1,vb)\). Differentiate the equation covariantly \(j\) times in space. The homogeneous equation for \(\nabla^j Y\) retains the same scalar coefficient and unitary transport, with \(-\nabla_i U^k\) acting on each of the \(j\) derivative slots. All remaining terms are bounded coefficients times derivatives of order strictly less than \(j\) or derivatives of the weighted source. This follows by the product rule and the curvature commutators of the fixed product and spin connections. On the derivative slots the homogeneous solution is pullback by the differential of the backwards flow, by the variational equation of that flow. For \(U_*=(2\kappa-1,-B)\) this backwards flow is a translation in \(\rho\) and \(\Phi_\tau^B\). With \(C_\epsilon\ge1\) as in (SD2), choose a fixed \(T>0\) so that
\[
 e^{-\epsilon^2 T/8}(2C_\epsilon e^{\beta_*\epsilon^2T})^{100}<1/4 .
\]
For a backwards block of length \(T\) lying in (SD5), its differential has norm at most \(2C_\epsilon e^{\beta_*\epsilon^2 T}\) for sufficiently small \(\eta_*\). To see this, embed the angular factor as the unit sphere and extend vectors by radial projection on a fixed tubular neighborhood. Comparing the paths with common final point gives a difference at most \(C_T\eta_*\) by the Lipschitz bound of \(U_*\). The matrices of their variational equations differ by at most \(C_T'\eta_*\) by the bounded second derivatives of \(U_*\) and (SD5) along the actual path. Integrating the linear difference equation gives a differential error at most \(C_T''\eta_*\). Only the model needs to be defined beyond the band for this comparison.

Each full block therefore contracts the homogeneous propagator by at least a factor four, for \(0\le j\le100\). Partial blocks are bounded by \(C_{\epsilon,T}\) using the first derivative bound. Composition gives an integrable exponential majorant in the elapsed time for every late propagator. On the early portion the same differentiated equations have the finite-time bound above. Apply variation of constants and induction in \(j\), evaluating the differentiated fields themselves at the stopping faces, without differentiating hitting times. This bounds all spatial derivatives of \(Y\). Finally use (SD4) successively for the time derivatives. Each replacement adds at most one spatial derivative and the coefficients and source have the stated mixed conormal bounds. This proves (SD3). \(\square\)

## MS-6c. Strong traces, curvature and junction

In shell units on a compact subband, (SD3) gives
\[
 \begin{split}
 &\|(n,W_1,W_2,W_3,W_4,\Gamma)\|_{C^{0,\sigma}_u C^{97}_{v,\omega}}
       +\|g\|_{C^{1,\sigma}_u C^{97}_{v,\omega}}\le C_\epsilon,\\
 &\|\partial_u(n,W_1,W_2,W_3,W_4,\Gamma,\partial_u g)
                           \|_{C^{96}_{v,\omega}}
                          \le C_\epsilon |u|^{-1+\sigma}.        \tag{SD6}
 \end{split}
\]
Here \(g,\Gamma\) are the coordinate metric and Christoffel symbols, and all fields use the same shell coordinates and units as GC-013a. The estimates apply across the **whole** front, also for finite repairs. For each subsequence converging off the front as in GC-013a the convergence in the first line holds with any \(\sigma'<\sigma\) and one fewer tangential order. It holds for the second line and for the full curvature in \(L^p_u C^{95}_{v,\omega}\) for
\[
                           1\le p<1/(1-\sigma).                \tag{SD7}
\]

**Proof.** Use \(Nn=-n^2-R_{\cdot N\cdot N}\). Even the crude \(n^2\) costs only \(O(w^{-1/3})\), so (SD3) gives the required derivative bound also after the indicated tangential differentiations. For \(NW_1\) the second Bianchi row at \(h=0\) uses
\(\bar m W_0-4A_{\bar m}W_0-4B_{\bar m}W_1\). The vector \(\bar m\) has bounded conormal coefficients and \(A_{\bar m},B_{\bar m}\) involve only the regular \(h_i,P_{e_i12},\operatorname{tr}n\). Thus this costs \(O_\epsilon(w^{-1+\sigma})\). For \(NW_2\), add \(N\mathcal P\) back to GC-013a (2), using (2)–(3) of MS-2a. Only \(W_0\) times a bounded coefficient and products of at most two weakly singular factors occur. For \(NW_3,NW_4\) use GC-013a directly. Integration from a cut separated from zero bounds the values, and integration over any subinterval of length \(h\) costs \(C_\epsilon h^\sigma\), also across zero because the repairs are smooth.

Apply (G2) to all frame components. Their first transverse derivatives now have the same Hölder bound, and the second ones satisfy the second bound of (SD6) because differentiating (G2) once uses at most one transverse derivative of a connection. The inverse frame stays uniformly bounded by the earlier nondegeneracy. Algebraic inversion and the product rule give the same assertions for the metric and then for \(\Gamma\), spending one tangential derivative there. No second differentiation of a singular curvature is involved. Compactness and interpolation give the first convergence. The \(p\)-th power of each second-line or curvature norm on \(|u|<h\) has integral bounded by
\(C_{\epsilon,p} h^{1-p(1-\sigma)}\). Delete this interval, use classical convergence, and let \(h\) tend to zero. This proves the second convergence and identifies weak derivatives by testing against smooth functions.

In particular \(B_m\) has a single transverse trace, so \(W_2-\mathcal P\) together with \(C_{\bar m}\) and this trace determines \(W_2\) itself. A jump of \(B_m\) cannot be ruled out by \(W_2-\mathcal P\) alone, as in GC-019. Here the metric and all first derivatives agree across the interface in the same marking. All quadratic connection terms converge uniformly, the curvature converges in (SD7), and there is no measure supported on the front in **any** component of the Riemann tensor. Distributional Ricci flatness follows. This argument uses neither a second fundamental form assigned arbitrarily to a rough null face nor an assumed positive-side comparison. PC is used only on the negative side. \(\square\)

## MS-6d. Consequence for the actual marked data

In addition to the preceding hypotheses assume the genuine vertex convergence and fixed regular extension of UE-005 and UE-006 §§2–3 or MS-4F. It is enough that the true limiting family obey (M2) in the crossing band, with the same transversality and bounds as there. The reference trajectory need not have constant \(v\). Put
\[
 \tau=\lambda/(1+\lambda),\qquad
 G=(\gamma/\lambda^2,\ c,\ \phi/\lambda),\qquad
 {\cal R}=-\partial_\lambda S-2(\phi'/\phi)S .
\]
All normalized functions are extended to the compactified endpoints. Use a fixed smooth product atlas of \([0,1]\times\mathbb S^2\) and its product connection. With the marked comparison of MS, for \(0<\beta<\sigma\) and (SD7),
\[
 \begin{split}
 &\|\Delta G\|_{C^{1,\beta}_{\tau,\xi}}
   +\sup_\xi\|\nabla_{\tau,\xi}^2\Delta G\|_{L^p_\tau}
   +\|\Delta S\|_{C^{0,\beta}_{\tau,\xi}}\longrightarrow0,\\
 &\sup_\xi\int_0^\infty\lambda\,|\Delta{\cal R}(\lambda,\xi)|_q\,d\lambda
                  \longrightarrow0 .                            \tag{SD8}
 \end{split}
\]
The second derivatives use their classical representatives off the crossing graph. Their values on that graph play no role on any ray. In particular the convergence includes joint \(W^{2,p}\) of \(G\). One may add the left sides to \(d_{\rm opt}\) on the class with finite norms. The curvature term is unchanged under common constant changes of length unit. In the Lie transported screen, \({\cal R}\) is the trace-free curvature endomorphism in the Jacobi equation, up to the overall Riemann convention. Indeed the Weingarten endomorphism is \((\phi'/\phi)I+S\). The derivative of the endomorphism in the Lie basis is its ordinary derivative because the connection matrix along the ray is this same endomorphism. Its Riccati equation follows by differentiating the Jacobi matrix twice and multiplying by its inverse. Taking the trace-free part and using \(S^2=\tfrac12\operatorname{tr}(S^2)I\) gives the formula. It holds almost everywhere, with no singular component by the argument below.

**Proof.** In the band of UE-005 use (SD6) for \(|u|\le .08,\ .95\le v\le 1.05\), hence \(|s|<1/10\), and ordinary convergence on the remaining closed strips separated from \(u=0\). At fixed \(u\) these estimates and (M2) give uniform \(C^{2,\sigma}_u C^4_\xi\) bounds on \(X,\lambda\) and the same convergence with smaller exponent. In detail the first variations through five angular orders converge by the integral equations of UE-005, whose coefficients are evaluated only in the tangential variables at fixed \(u\). Their right sides for \(P'\) and \(\lambda''\) are now uniformly \(C^{0,\sigma}\) by (SD6) and the bounded first derivatives of the paths and variations. Taking differences and interpolating gives the assertion. This also controls through two ordinary derivatives the inverse \((\lambda,\xi)\mapsto(u,\xi)\), since \(|\lambda'|\) has a fixed positive lower bound. Thus the fixed-\(u\) pullback metric in (M3) and the physical cut metric have uniform joint \(C^{1,\sigma}\) bounds and converge in \(C^{1,\beta}\). For second derivatives at fixed \(u\), only an ordinary second derivative of the spacetime metric can cost \(C_\epsilon |u|^{-1+\sigma}\). For example \(\partial_u^2\partial_\xi X=\partial_\xi P'\) uses only tangential derivatives of \(\Gamma\). After inversion all second derivatives of the physical metric are bounded by
\[
 C_\epsilon\big(1+|\lambda-\lambda_j(0,\xi)|^{-1+\sigma}\big)
\]
with the corresponding estimate for the limit. Algebraic normalization preserves these estimates by cut nondegeneracy. The crossing graphs converge uniformly. For each \(h>0\) the union of the two \(h\)-strips is eventually contained on each ray in the \(2h\)-strip of each graph. Its contribution to each \(p\)-th power integral is at most \(C_{\epsilon,p}h^{1-p(1-\sigma)}\), uniformly **before** taking the direction supremum. Off this set use ordinary convergence and then let \(h\) tend to zero. The common continuous first derivatives show by integration by parts that no graph measure occurs in the second derivatives.

On the early regular segment use the high order affine and angular convergence of UE-005 §1. At zero divide the Jacobi fields by \(\lambda\) by writing \(J/\lambda=\int_0^1 J'(s\lambda)\,ds\), which preserves the necessary orders. There \(S=O(\lambda)\) uniformly and \(\phi'/\phi=O(1/\lambda)\). On the regular outer piece use the fixed-width splice and the differentiated Raychaudhuri equation of UE-006 §2, or MS-4F for (F). The normalized round pullbacks on the different tails converge through order 85 by construction.  In the tail \(S={\cal R}=0\), \(c\) is fixed in \(\lambda\), and \(\phi/\lambda=A+B(1-\tau)/\tau\) with convergence in high angular orders. This yields the first line on the whole compactification. For the second line \(\partial_\lambda S\) converges in the asserted ray norms on the compact nonzero crossing region by the first line. The remaining regular product converges there uniformly. At zero use the uniform bounds just proved and delete an interval of length \(h\) at cost \(O(h^2)\) in the weighted integral. The regular remainder has classical convergence. This proves (SD8). A change of fixed tetrad replaces \((\lambda,\xi)\) by \((f(\xi)\lambda,\Theta(\xi))\) for a smooth positive \(f\) and sphere diffeomorphism. This gives a smooth bi-Lipschitz transformation up to the compactified endpoints with rays mapped to rays. Normalization introduces only smooth angular multipliers or conjugations, and \({\cal R}\) acquires \(f^2\) and angular conjugation. Hence it preserves the convergence. \(\square\)

The order of quantifiers is essential. Fix the shape and then the nonzero seed, choose the flow block, the tolerance, \(K\) and \(w_0\), and only then take the sequence to zero repair radius. This gives no claim of \(L^2\) control of the curvature across the front, convergence of second derivatives uniformly, or a topology on complete spacelike data. It does not assert analogous signed transport in the separate future evolution. The existence estimates and the proof of (NC) still have their own dependencies.
