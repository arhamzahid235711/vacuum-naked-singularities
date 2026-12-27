# GC-023. Minimal SR input for the raw axial reference

**Status and scope.** The following replaces the use of SR Lemma 16.1, Proposition 17.1 and the intermediate lapse construction in BG-I. It derives the needed bounds from the indicated, separately meaningful assertions of SR Theorems 9.1 and 16.1. It does not reprove the SR existence or constraint-propagation theorem. The estimates from the two theorems used here do not require interpreting the suspect signed lapse asymptotic in Lemma 16.1, or any statement of §18. We use lines of the checked arXiv:2204.09891 TeX source `sr/sr.tex` and refer to GC-010, GC-011, GC-015 and GC-017 for notation. These statements are for the original angular marking in GC-017 §§a–e.

## GC-023a. Exact list of external assertions

Use the following imported portions.

1. Theorem 9.1 (lines 3239–45) produces the induced self-similar metric with the given admissible seeds, on the whole open interior away from the axis. Theorem 16.1 (lines 5137–42 for its setting and 5619–22) asserts \({\rm Ric}=0\) there. The double-null metric and normalization are at lines 585–87, 603–19 and self-similarity at 2554–71. It suffices to have vacuum in the ordinary smooth interior to the low orders needed for the geometric equations, or in the corresponding distributional sense with the stated local regularity.
2. Theorem 9.1(1) gives a constant \(\kappa\) and a split \(l=\log\Omega=t+h\) with \(t=\log\Omega_{\rm sing}\) spherical and \(h=\log\Omega_{\rm boun}\). Take only \(|\kappa|\) and the individual bounds from \(\mathscr B_{00},\mathscr B_{01},\mathscr B_1,\mathscr B_2\) in its nonnegative sum, at lines 3244–49. The particular terms used are at lines **1081–82, 1088–89, 1091, 1100–01, 1105, 1107–09**. In particular none of the estimates in this proof use a term with an unbound index in the last line of the theorem's long norm, the three-argument \(\check{\mathscr S}\) at 1083, or the bare \(\mathscr A\) symbol. The explicit interpretation of the selected norms is recalled below. When one uses only weak vacuum statements one may use also the ordinary local \(v\) regularity of \(g,b,\mathfrak A\) from \(\mathscr A_1,\mathscr A_2\) in that same theorem (see §b).
3. The only prescribed projections used are at lines 3308–10 in Theorem 9.1(3). The two seeds are fixed exactly as in GC-017 (1). The source normalizes them at 2972–78. For axial invariance use the conclusion in Theorem 9.1(4), lines 3312–18, on the zeroth derivative terms of the norms of \(g-(1+v)^2 q\) and \(b\). Equivalently it suffices that the produced \(g_0,b_0\) are axially invariant for those seeds. The estimate for \(C_0-2\) at lines 3250–52 is not needed here.
4. The only remaining elliptic input is ordinary elliptic theory as in GC-015. We do not use the SR theorem on existence of a particular glued exterior, or smoothness in an unspecified central chart.

All small constants below may depend on the fixed angular shape and derivative budget. Put \(E=\epsilon_{\rm SR}\|(T_{\rm low},T_{\rm high})\|_{H^{N_1-3}}\). For the fixed seed \(E=O_\gamma(\epsilon)\), where \(\epsilon=d_\gamma\epsilon_{\rm SR}\) is the effective twist amplitude of GC-017. \(E\) controls the selected terms in item 2. The \(\epsilon^{9/10}\) in SR line 1089 is \(\epsilon_{\rm SR}^{9/10}\) here.

**Orders.** SR lines 566–77 permit any sufficiently large \(N_1\), with \(N_2=\lfloor3N_1/4\rfloor\), then sufficiently large \(\ell_0\), sufficiently small fixed \(\check\delta>0,\check p>0\) and finally \(\epsilon_{\rm SR}\) small. Choose \(K\) larger than every order demanded of the interior by both the desired true physical estimates *and* the exterior construction. These include the angular orders on the characteristic data, not merely \(k=300\) or \(J=600\) in the final application. For example, one first counts through the \(4k'+12\) in GC-010f at the required \(k'\) there, then through the extra angular orders of GC-018 (its §c allows eight per ordinary null derivative plus fixed reserve) and the profile and seed differentiations in GC-017. All these counts are finite and independent of the SR exponents. One may increase \(K\) arbitrarily before choosing the SR parameters. For the argument here \(N_2\ge4(K+20)\) suffices. Choose \(\check\delta<1/4\); the use of \(\check p\) below needs only that it may be chosen sufficiently small depending on the fixed counts and the desired final small loss. Choose \(\gamma\) small as required by the angular transport at those orders, then \(d_\gamma>0\) such that the seed bound holds and only then \(\epsilon_{\rm SR}\) small. No uniformity as \(N_1\to\infty\) or \(\gamma\downarrow0\) is used.

## GC-023b. Direct consequences of the weighted norm definitions

Restrict to \(u=-1,\ -1<v<0\), and write
\[
      x=-v,\quad R=1+v,\quad T=v\partial_v,\quad
      m=\Omega^2,\quad g=\gamma,\quad B=b^A\partial_A .
\]
The norms in SR's bootstrap definitions explicitly use \(R^2q\) for angular tensor lengths and index operations (line 1008), with fixed round area for integration. At lines 1019 and 1026–27 the \(\mathscr S,\check{\mathscr S}\) norms control the spherical \(L^2\) of each angular derivative \(Z^{(\alpha)}\), multiplied respectively by \(R^{p_1} x^{p_2}\) and \(R^{p_1}x^{p_2+|\alpha|p_3}\). The rotation Lie derivatives at lines 841–45 control ordinary angular derivatives on a finite atlas: the rotations span the tangent bundle, and interchanging their order produces lower orders since their commutators are constant linear combinations of rotations. Two extra angular orders suffice for a supremum estimate by Sobolev. For a vector in angular coordinate components the \(R^2q\) length gains one factor \(R\), and for a covariant two-tensor it costs \(R^{-2}\).

On the half \(0<x\le1/2\) the selected terms therefore give, at any angular order \(s\le N_2-5\),
\[
\begin{split}
 &|t+\kappa\log x|+|T(t+\kappa\log x)|+\|h\|_{C^0}
                         \le C E,\\
 &\|h\|_{C^s}+\|Th\|_{C^s}\le C E x^{-\epsilon_{\rm SR}^{9/10}},
 \qquad
 \|(-T-B)h\|_{C^s}\le C E x^{1/4},\\
 &\|g-R^2q\|_{C^s}+\|B\|_{C^s}\le C E,\\
 &\|\partial_v(g-R^2q)\|_{C^s}\le C E x^{-\check p-2\kappa},\qquad
   \|\partial_v B\|_{C^s}\le C E x^{-50\check p(s+3)-2\kappa}.
                                                               \tag{1}
\end{split}
\]
Here \(B\) acts by the ordinary angular derivative on scalars. The first estimate uses spherical symmetry of \(t\) and the zeroth supremum in the \(h\) norm. The second uses precisely the two different last exponents \(\epsilon_{\rm SR}^{9/10}\) and \(-1/4\) of line 1089. In the \(B\) derivative bound the maximal angular exponent in the \(\check{\mathscr S}\) term is \(50\check p(1+s+2)+2\kappa\) after Sobolev. These estimates require no sign choice on \(\kappa\).

On the other half \(0<R\le1/2\) the norms in lines 1081, 1091, 1100, 1105 directly give, for \(j=0,1\),
\[
 \|\partial_v^j l\|_{C^s}\le CE R^{1-\check\delta-j},\quad
 \|\partial_v^j B\|_{C^s}\le CE R^{-\check\delta-j},\quad
 \|\partial_v^j(g-R^2q)\|_{C^s}\le CE R^{3-\check\delta-j}.
                                                               \tag{2}
\]
These are weaker than the improved axis estimates asserted later in SR. They suffice.

On ordinary compact subintervals of the open interval the equations have their ordinary interior meaning. In particular, \(-1/2\) is not an internal boundary. If taking the equations weakly, the \(\mathscr A_1,\mathscr A_2\) terms at lines 1051, 1060–71 give \(b,g,\mathfrak A\) locally \(H^2_v\) at many angular orders and thus \(C^1_v\) across that point. Here \(\mathfrak A=\tfrac12 m^{-1}g^{AB}\partial_v g_{AB}-2/R\) by line 1073. In a regular band about \(-1/2\), (1)–(2) and the formula show \(\mathfrak A=O(E)\) on both halves. The denominator \(\mathfrak A+2/R\) is strictly positive. The same formula solves for \(m\), which is then locally \(H^1_v\) and continuous. The first-derivative bounds on either half give local Lipschitz regularity. In the weak vacuum interpretation the transport equations in §c therefore apply across this cut: the second-derivative terms are distributional derivatives of bounded first-order quantities, and multiplying such terms by Lipschitz coefficients is defined by divergence and the ordinary product rule. Equivalently one can derive the identities by local smoothing, where all quadratic terms converge in \(L^1\) and the linear first-order derivatives converge distributionally. The first-order system below then recovers ordinary interior regularity and the common one-sided values.


## GC-023c. Finite conormal recovery and the exact lapse normalization

Work in angular **coordinate covariant indices** with
\[
 X=\frac{\partial_v g}{2m}=\tfrac12 C g+H,\quad
 Y=-g+\tfrac12\mathcal L_B g+v mX,\quad
 \mu={\rm tr}_g Y,\qquad
 \zeta=-\frac{g(\partial_v B,\cdot)}{4m},\qquad
 \eta=\zeta+d_\theta l,\quad \bar\eta=2d_\theta l-\eta,\quad
 P=-\tfrac12(T+B)l .
\]
These definitions give \(X=\Omega^{-1}\chi,\ Y=\Omega\underline\chi,\ P=\Omega\underline\omega\) at \(u=-1\). The lapse sign follows from SR lines 609, 617, 2567–71, without use of either asymptotic formula. Let
\[
 \rho=-K_g-C\mu/4+H\cdot\widehat Y/2,\quad
 {\cal E}=\nabla_g\widehat\otimes\eta+\eta\widehat\otimes\eta .
\]
The closed equations in these variables are
\[
\begin{split}
 T l&=-B l-2P,\\
 \partial_v g&=2mX,\qquad
 \partial_v B=-4m(\eta-d_\theta l)^\sharp,\\
 \partial_v C&=-m(C^2/2+|H|_g^2),\\
 \partial_v\eta&=\operatorname{div}_g(mH)-\tfrac12 d_\theta(mC)
                                      +mC\bar\eta,\\
 \partial_v P&=m(\rho/2+|\eta|_g^2/2-\eta\cdot\bar\eta),\\
 T H&=-\mathscr L_{g,B}H+4PH+{\cal E}-\tfrac14 C S_g B
                                      +v m|H|_g^2g.                 \tag{3}
\end{split}
\]
These are geometric equations in the supplied interior. For the trace differentiate the normalized outgoing expansion and use affine Raychaudhuri. The torsion equation follows from \(\partial_v\eta=\Omega\chi\cdot\bar\eta-\Omega\beta\) in coordinate components, substituting the outgoing Codazzi identity \(m^{-1}\Omega\beta=-\operatorname{div}H+\tfrac12(d_\theta C+C\eta)-H\cdot\eta\). The formula for \(P\) follows from the outgoing derivative of \(\underline\omega\) and Gauss. For the last line use GC-017 (10)–(11), which is an identity for any self-similar vacuum solution. In particular the \(-4P\) on the left before solving for \(TH\) is fixed by the product rule. These derivations do not use limits of any coefficient or the bounds to be proved.

Write \(O_-(E x^a)\) for \(O_\beta(E x^{a-\beta})\) at a preassigned finite set of derivatives for any prescribed small \(\beta>0\), with the input loss chosen sufficiently small first. From (1), \(m^{\pm1}=O_-(1)\) and \(m^{\pm1}-1=O_-(E)\) including the required angular derivatives. Indeed \(l=-\kappa\log x+O(E)\), \(|\kappa|\le C E\), and \(|e^{2l}-1|\le2|l|e^{2|l|}\). The angular product rule uses only finitely many factors from (1). The same bounds apply to the inverse. In the following \(G^\circ\) denotes the exact flat value as a function of \(v\), including \(g^\circ=R^2 q,\ X^\circ=R q,\ C^\circ=2/R,\ Y^\circ=-R q,\ H^\circ=0\). The definitions and (1) give
\[
       G-G^\circ=O_-(E)\qquad
       (G=g,B,l,C,H,\eta,\bar\eta,\zeta,P,Y,\rho)
\]
through angular order \(N_2-9\), say. In this statement \(P\) already has an \(O(E)\) bound using the \(Tt\) and \((-T-B)h\) lines of (1).

Subtract the full flat solution on the right sides of (3). Each term in the difference contains at least one deviation with its small factor. The explicit \(\partial_v\) equations thus give \(\partial_v(G-G^\circ)=O_-(E)\) for \(G=g,B,C,\eta,P\) through two fewer angular derivatives. There is no \(1/v\) on these right sides. All five quantities have limits at zero, and
\[
 \big(G-G^\circ\big)-\big(G_0-G^\circ_0\big)=O_-(E x),\qquad
      G_0-G^\circ_0=O(E).
                                                                    \tag{4}
\]
The second bound follows by evaluating at one ordinary point and integrating to zero. In particular there is no need to import a singular limiting torsion or expansion from an asymptotic lemma.

Now \(2P=(-T)t+(-T-B)h\), since \(t\) is spherical. The second term tends to zero by (1). The first therefore tends to an angular constant \(2P_0\). Since \(t+\kappa\log x\) is bounded and \(T=x\partial_x\), a nonzero limit of \(T(t+\kappa\log x)\) would give unbounded logarithmic growth. Consequently
\[
                             2P_0=\kappa .                          \tag{5}
\]
This is an exact implication of the selected theorem statements. It uses neither the nonspherical lapse equation of SR Proposition 10.1 nor its propagation through the iterations. It also does not require \(x^\kappa\Omega\to1\) on the interior.

For higher conormals every right side of (3), after adjoining \(T m=2mT l\) if desired, is a smooth expression in the variables, \(m^{\pm1},g^{-1}\), and at most two angular derivatives. The only second angular derivative needed is contained in \(K_g\). In particular no higher \(T\)-order occurs on the right. Multiply each \(\partial_v\) equation by \(v\), and apply \(T^j\) to the equations for \(T\) of the variables. By induction all deviations at order \(j+1\) are \(O_-(E)\) at two fewer angular derivatives than at order \(j\). For \(g,B,C,\eta,P\) every differentiated term still has the factor \(v\); their positive-order \(T\) deviations are \(O_-(E x)\). An equivalent statement follows by applying \(T^j\) directly to their \(\partial_v\) equations. These bounds are valid for every \(0\le j\le K+3\) with at least \(K+10\) ordinary angular derivatives remaining for the indicated choice of \(N_2\). For each finite step the product and inverse formulas use a finite number of factors. Choosing the initial \(\check p,\epsilon_{\rm SR}\) so each elementary loss is less than the desired loss divided by that total number, enlarged for the extra derivatives, justifies the convention \(O_-\). Regular subintervals away from \(0,-1\) have the corresponding ordinary high-order bounds by the same system, since \(1/v\) is bounded there.

This proves directly all inputs preceding GC-011b (3). In fact (4), \(Y=-g+\mathcal L_B g/2+vmX\), the angular formulas for the connection and Codazzi fields, the Volterra equation for the parallel frame, and the incoming and outgoing Sachs equations give GC-011b (4) with the stated conormal reserves. The small factor in the normalized flat increments is preserved by subtracting each *full* flat equation before estimating. This verifies the part used in GC-017b–c without any assumption on the exterior. The refined \(H\) trace and the derivative powers of the affine metric follow next by GC-017c–d, not from a bare Hölder assertion.

As a source consistency check, SR line 5154 uses \(\log\Omega-\kappa\log x\) as a uniformly bounded expression at zero angular order. Together with the \(\mathscr B_{00},\mathscr B_{01}\) terms above this would give \(2\kappa\log x=O(E)\), impossible for the twist derived below. The bounded combination has a plus sign. SR line 6276 also sets \(\kappa=P_0/2\), inconsistent with direct integration of the preceding equation at 6274. Both displays are unnecessary. Equation (5) agrees with the actual normalization of the indicated four-tuple at SR line 6496.


## GC-023d. Axis and vertex normalization from the weaker bounds

Use the coordinates of GC-015, \(\mathfrak t=-(u+v)>0,\ \rho_s=v-u,\ X_{\rm cart}=\rho_s\omega,\ z=X_{\rm cart}/\mathfrak t\). On \(u=-1\), \(\rho_s=R\). The homogeneous rescaling to \(\mathfrak t=1\) near the axis has factors bounded above and below. Here (2) gives for the covariant shift \(b_A=g_{AB}B^B\) the estimates \(O(E R^{2-\check\delta})\), \(\partial_v b_A=O(E R^{1-\check\delta})\), and \(|B|_g^2=O(E^2R^{2-2\check\delta})\) with the same angular and radial derivative rule. In the Cartesian metric each \(d\omega\) costs \(1/\rho_s\). The spatial Cartesian derivatives of angular coefficients and of the polar basis cost at most one further such factor. The time derivative follows by homogeneity. Thus in the fixed chart about \(\mathfrak t=1\)
\[
   |g_{(4)}-\eta_{\rm M}|\le C E |z|^{1-\check\delta},
    \qquad
   |\partial g_{(4)}|\le CE |z|^{-\check\delta}
                         \quad\text{near }z=0.
\]
The extension by its flat value is continuous with the weak derivative given by the classical one away from the axis, as integration across a small sphere shows. For \(p=12\) and \(\check\delta<1/4\) this proves a \(W^{1,p}\) estimate \(O(E)\). Away from the axis on \(|z|\le .95\), at fixed positive distance from both the axis and the light cone, (3) already gives the higher regular bounds.

Only one modification of GC-015 is needed. In its Step 2 the reduced homogeneous wave operator has principal part \(A^{ij}\partial_{ij}\) with \(\|A-A_*\|_\infty=O(E)\), and the first- and zeroth-order coefficients arising from the old Christoffel symbols now have \(L^{12}\) norm \(O(E)\). They are still an \(O(E)\) operator from \(W^{2,12}\) to \(L^{12}\) since \(W^{2,12}\hookrightarrow C^1\) on the three-dimensional ball. Thus the Dirichlet Neumann series, the \(W^{2,12}\) smallness of the coordinate change and inverse, and the \(C^1\) closeness hold as written. The wave metric has the same \(W^{1,12}\) bound used in Step 3: composition of \(W^{1,12}\) with the near-identity bi-Lipschitz map is bounded by the chain rule and change of variables, and the factors of its first derivative have \(W^{1,12}\) bounds by Step 2. The proof from Step 3 on, including the weak equation through the missing point and classical smoothness in a smaller wave chart, uses just that \(W^{1,12}\) estimate and regular bounds on the annular overlap. Step 4 and the quantitative scaled chart on the full core are unchanged.

In particular the original Cartesian marking is \(C^1\) relative to a smooth chart at each regular vertex. \(g_{(4)}\) has value \(\eta_{\rm M}\) there in this marking, and \(\Omega\to1\). Return to the original future time \(t=u+v\) for the vertex assertion. Along \(u=\mathrm{const}\) with the original angular label fixed, \(\Omega^{-2}\partial_v\) has Cartesian components tending to \((1,\omega)\). The \(C^1\) change of coordinates gives its definite limit in the smooth chart. The geodesic equation there, with this finite initial velocity, extends the outgoing null ray through the vertex. Consequently the clock of GC-017e is the one normalized by the actual marked vertex tetrad, with no angular renormalization. The integral of the lapse deviation has the stated angular bounds on the inner interval already from (2). This proves all core inputs previously obtained from the improved axis estimates.

## GC-023e. Curl normalization and possible conflicts

The raw seed is \(B_*=\beta(\theta)\partial_\phi\) with \(\beta'(\theta)=a(\theta)/\sin\theta\) and \(\beta(\pi/2)=0\). Its rotational mode vanishes; it is smooth at the poles since \(\beta\) is constant there. All projections of scalar functions in the seed equations are the *round* projections at SR lines 865–73. The operators inside those projections are for the actual cut metric and use the metric dual of the shift. The unhalved convention for \(S_g\) is explicit at lines 637–38, and line 816 gives
\[
             \operatorname{curl}_q\operatorname{div}_q S_q B
                      =(\Delta_q+2)\operatorname{curl}_q B .
\]
In these conventions the fixed low seed has zero \(\ell=1\) projection and is supported on \(2\le\ell\le\ell_0\); the high seed is supported on \(\ell>\ell_0\). Thus both the admissibility at lines 2972–74 and the equalities in Theorem 9.1(3) are meaningful and compatible for these seeds. The former allows \(\ell=1\), whereas the latter has only \(2\le\ell\le\ell_0\) on the left and \(\epsilon_{\rm SR}T_{\rm low}\) on the right. That cannot be correct for arbitrary nonzero \(T_{{\rm low},1}\). It does not affect this application. The iteration itself has \(\mathfrak W(0)=\epsilon_{\rm SR}T_{\rm high},\ \mathfrak p(0)=\epsilon_{\rm SR}T_{\rm low}\) at lines 4464 and 4479; the missing amplitude in the separate mode-one endpoint at 4487 makes no difference for zero mode-one data. In the reconstruction at 4490 the extra factor \(R^2\) in the high-mode equation is one at the boundary. No assertion about the actual mode-one output is needed.

The axial generator \(Z^1=\partial_\phi\) kills \(q\) and both scalar seeds. The theorem first chooses a solution, then quantifies over the test vector and \(0<\hat\epsilon<\epsilon_{\rm SR}\). Its bound on the Lie derivatives of the indicated fields in particular includes their zeroth angular derivative. The constants in this estimate are independent of \(\hat\epsilon\) by SR's stated convention, lines 574–77. Letting \(\hat\epsilon\) tend to zero therefore gives invariance, also at the trace by (4). This argument uses the estimate on the underlying fields and does not require that rotation generators commute with one another.

For precision one can track the first nonzero numerical coefficients without importing any formula from §18. At the boundary incoming Raychaudhuri gives
\[
 D-BD=D^2/2+\tfrac14|S_{g_0}B|^2-8P_0+4P_0D,\qquad
 D=\operatorname{div}_{g_0} B .
\]
Here \(B\) denotes \(B_0\) from (4). With constant \(P_0\), integration gives \(8P_0|S^2|_{g_0}=\int(|S_{g_0} B|^2/4-D^2/2)\,dA_{g_0}\). First \(P_0=O(E^2)\), then \(D=O(E^2)\) including the spare angular orders by the pointwise equation. The difference between the true and round angular differential expressions applied to \(B\) is \(O(E^2)\) at the required orders because \(g_0-q,B=O(E)\). Hodge inversion now gives
\[
             B=\epsilon(B_*+c_\epsilon\partial_\phi)
                         +O_\gamma(\epsilon^2),\qquad c_\epsilon=O_\gamma(1),
\]
as in GC-017b. The factor of the nonrotational part is exactly \(d_\gamma\epsilon_{\rm SR}\) by both projected equations. A different choice of orientation for curl on both sides of the seed definition changes neither conclusion. Since \((S_qB_*)_{\theta\phi}=a\sin\theta\) is its only independent nonzero component, \(|S_q B_*|^2=2a^2\), and putting \(A=\int_0^\pi a^2\sin\theta\,d\theta\) gives
\[
 P_0=\epsilon^2 A/32+O_\gamma(\epsilon^3),\qquad
 \kappa=\epsilon^2 A/16+O_\gamma(\epsilon^3),\qquad
 D=\epsilon^2(a^2/2-A/4)+O_\gamma(\epsilon^3).
\]
In particular \(\widehat Y_0=S_{g_0}B/2\) has size \(\epsilon/\sqrt2+O_\gamma(\epsilon^2)\) on the central band. These normalizations agree with GC-017 and with the selected unambiguous theorem statements. The amplitude-dependent value of \(\kappa\) has been derived instead of read from a contradictory asymptotic display.

**Conclusion.** BG-I can be based on the individually stated assertions of Theorems 9.1(1),(3),(4) and 16.1 alone, using the ordinary geometric meaning of vacuum on the open set. The proof of that external existence statement, including the constraint propagation in §16, remains external. Literal simultaneous assertions including the wrong sign at 5154, or including arbitrary mode-one seeds in line 3309, are not needed. There is no extra hypothesis on a chosen lapse trace, mode-one rotation, smooth vertex normalization or high-order regular-axis chart for the selected raw family.

