# GC-028. Whole old data after either exact construction

**Status and scope.** This supplies the coefficient and data checks for the two prescriptions of GC-027, using MS-6c and the cap and expansion estimates of UE-014, UE-016 and MS-7. The geometric derivation of the corner equations themselves does not use those estimates. It uses neither the original numerical corner equations as a black box nor the far propagation theorem. Use the TeX line numbers of RSR arXiv:1912.08478v2 and SR arXiv:2204.09891v1. Statements about particular numerical displays refer only to those versions.

## GC-028a. Which two objects are prescribed

1. In GC-027a–h, the *true direction* data are exactly (1) there. The azimuthal coefficient in the conformal chart is determined by the projected inverse. No claim is made that the coexact error in that chart obeys the much higher power of RSR line 1530. Its exterior uses the old geometric auxiliary shear and terminal condition, the full old auxiliary wedge and the original shifted §8 overlap.
2. In GC-027i, the *conformal chart* field is exactly \(\epsilon\beta J\). Here (26) gives the literal normalized RSR four-tuple including lines 1513 and 1518–56. The true direction data are the induced finite Sobolev inputs (27), admissible by SR lines 2972–78 and 3309. This is a second construction. There is no identification of the two resulting references with one another, or with an otherwise unspecified existential witness.

In both, the choice of the fixed point, angular alignment and *whole* exterior continuation is made once before the repair radius varies. The comparison object includes the original interior, auxiliary wedge through the regular crossing collar and the whole specified later cone. One does not read the later profile from its first nonzero mode, its slope, or the near expansion only.

## GC-028b. First-principles corner calculation

Work in undilated units. On the original front \(H\) write \(r=-u,\ g_{AB}(H)=r^2 g_{0\,AB},\ b=B/r\) with **upper** angular index on \(b\), \(D=\partial_u+b\), \(L=\partial_z=-2\nabla u\), \(g(D,L)=-2\). Here \(z\) is transverse affine distance with zero on \(H\), increasing toward the old positive-\(v\) exterior. The fields \(\mu,\theta,Y,X\) below are the physical traces and forms, not rescaled by \(r\). Put
\[
\begin{split}
 Y_{AB}&=g(\nabla_A D,E_B),\quad X_{AB}=g(\nabla_A L,E_B),
 \quad \mu=\operatorname{tr}Y,\quad\theta=\operatorname{tr}X,\\
 \eta_A&=-g(\nabla_A D,L)/2,\quad \nabla_D D=\chi_D D,\qquad
       \chi_D=-2\kappa/r .
\end{split}
\]
Indeed in the power coordinate \(y=v^{1-2\kappa}/(1-2\kappa)\) on the exterior, the lapse along \(H\) is \(r^\kappa\). The gradient \(-2\nabla y=\Omega_y^{-2}D\) is affine and \(2D\log\Omega_y=-2\kappa/r\). Thus \(r(\Omega\underline\omega)=\kappa/2\) with the usual \(\underline\omega=-\tfrac12 e_3\log\Omega\). The metric dual shift at the front is \(r B_A\), as required by RSR line 2458. The contravariant sign \(u^{-1}B\) in line 2475 cannot give this value.

Use screen coordinates Lie propagated by \(D\) for computing derivatives on the front. Write \(\mathcal R(X_1,X_2)=[\nabla_{X_1},\nabla_{X_2}]-\nabla_{[X_1,X_2]}\). The metric connection identities are
\[
 \nabla_A D=Y_A{}^B E_B+\eta_A D,\quad
 \nabla_A L=X_A{}^B E_B-\eta_A L,\quad
 \nabla_D E_A=\nabla_A D,\quad
 \nabla_D L=2\eta^B E_B-\chi_D L .
\]
The \(Y\) equation gives \(D\mu=\chi_D\mu-|Y|^2\) by \(\mathrm{Ric}_{DD}=0\). For the torsion, differentiating its definition gives
\[
 (\mathcal L_D\eta)_A=-\tfrac12g(\mathcal R(D,E_A)D,L)
                           +\nabla_A\chi_D-Y_A{}^B\eta_B.
\]
By \(\mathrm{Ric}_{AD}=0\) the first term equals the **negative** of
\(
 \sum_i g(\mathcal R(e_i,E_A)D,e_i)
  =(\operatorname{div}Y)_A-\nabla_A\mu+\mu\eta_A-Y_A{}^B\eta_B
\)
in an orthonormal screen. Hence
\[
 \mathcal L_D\eta+\mu\eta=d\chi_D-\operatorname{div}Y+d\mu .
\]
For the other form, direct differentiation gives
\[
 (\mathcal L_D X)_{AB}=g(\mathcal R(D,E_A)L,E_B)
  +2\nabla_A\eta_B-\chi_D X_{AB}+ X_A{}^C Y_{BC}+2\eta_A\eta_B.
\]
The symmetric part of the curvature term is isotropic with trace \(-2K-\mu\theta+X:Y\). Indeed \(\mathrm{Ric}_{AB}=0\) makes it the negative of the purely tangential curvature contraction. The normal part of \(\nabla_AE_B\) is \((X_{AB}D+Y_{AB}L)/2\), so its Gauss correction in that contraction is
\(
 [\mu X_{AB}+\theta Y_{AB}-2X_{(A}{}^CY_{B)C}]/2
\),
isotropic by the two-dimensional trace-free square identity. Subtract the derivative of the metric using \(\mathcal L_D\gamma=2Y\). Equivalently put
\(
 \mathfrak D T=\mathcal L_D T-2Y_{(A}{}^CT_{B)C}
\)
on two-tensors. Taking trace and trace-free parts gives
\[
\begin{split}
 D\theta+(\mu+\chi_D)\theta&=-2K+2\operatorname{div}\eta+2|\eta|^2,\\
 \mathfrak D\widehat X+(\mu/2+\chi_D)\widehat X
   &=\nabla\widehat\otimes\eta+\eta\widehat\otimes\eta
                                   -\theta\widehat Y/2 .
\end{split}                                                        \tag{1}
\]
Only tangential derivatives of first-order quantities occur. At low regularity, apply these formulas first on the regular power side to the incoming sheets \(y>0\), with their own null normals. All terms in these vacuum identities are first-order traces, their tangential derivatives, intrinsic curvature or smooth algebraic functions of those fields. They pass to the limits on compact portions of \(H\) by GC-010, GC-018 and the one-sided estimates. No second transverse derivative is taken at \(H\).

Let \(d_0=\operatorname{div}_{g_0}B\), \(S B=\mathcal L_Bg_0-d_0g_0\). With the unhalved \(\widehat\otimes\) of RSR lines 554–55 one has
\[
 Y=r(-g_0+\mathcal L_Bg_0/2),\quad
 \mu=(-2+d_0)/r,\quad \widehat Y=r S B/2,\quad
 \theta=C/r,\quad \widehat X=r H_0,\quad\eta=\eta_0 .
\]
Here the last three equalities hold on the homogeneous joined front. The exterior imposed data are constructed to have exactly these traces. Substituting in the preceding identities gives
\[
\begin{split}
 d_0-Bd_0&=d_0^2/2+|S B|^2/4-4\kappa+2\kappa d_0,\\
 (2-d_0-\mathcal L_B)\eta_0&=\tfrac12(\operatorname{div}S B-d d_0),\\
 B C+(-1+d_0-2\kappa)C&=-2K_0+2\operatorname{div}\eta_0+2|\eta_0|^2,\\
 (\mathscr L-2\kappa)H_0&=\nabla\widehat\otimes\eta_0+
               \eta_0\widehat\otimes\eta_0-C S B/4=:\mathcal F,\\
 (\mathscr L T)_{AB}&=(\mathcal L_B T)_{AB}
                    -(S B)^C{}_{(A}T_{B)C}-d_0T_{AB}/2 .
\end{split}                                                        \tag{2}
\]
In the second line \(d d_0\) denotes the angular differential. All unmarked operations in (2) use \(g_0\). In particular the divergence term at RSR line 2324 needs \(1/2\), line 2343 is unchanged, the last term at 2368 needs \(1/4\), and the \(+4\Omega\underline\omega\) on the left at SR lines 6407,6414 must have the opposite sign at the corner. The operator \(\mathscr L\) is exactly RSR line 1866. A demand for both printed RSR coefficients simultaneously with the geometric twist fails already in the torsion equation. Subtracting would give \(\operatorname{div}S B=0\), whose pairing with \(B\) is \(-\tfrac12\int|S B|^2\). This contradicts either nontrivial construction.

For clarity the affine first jet can be read off without changing lapse variables. At \(z=0\), \(g_{uA}=-b_A,\ g_{uu}=|b|^2,\ g_{uz}=-2,\ g_{zz}=g_{zA}=0\). With \(b\) *held fixed* in taking the contractions in the affine metric, Koszul's formula gives \(2g(\nabla_A L,D)=\partial_zg_{uA}+b^B\partial_z\gamma_{AB}=4\eta_A\), and \(2g(\nabla_D L,D)=4\chi_D\). Hence
\[
 \partial_z\gamma=2X,\quad
 \partial_zg_{uA}=4\eta_A-b^B\partial_z\gamma_{AB},\quad
 \partial_zg_{uu}=4\chi_D-8 b^A\eta_A+b^A b^B\partial_z\gamma_{AB}.
\]
This gives the coefficient \(-1\) in the middle expression at SR line 6482. These are precisely the homogeneous first-jet data used by the common affine comparison, with no assertion that (U1) alone prescribes \(H_0\).


## GC-028c. The free auxiliary choice versus what the equations force

The auxiliary outgoing sheet is \(u=-1\), not the final physical design cone. RSR lines 2365–71 impose a linear profile with a **constant** forcing in \(\lambda=v/r\) and terminal value zero at \(a_0=\underline v\). The old angle frame is used. Lines 2464–68 prescribe the symmetrized shear against the moving metric and the constant normalized lapse. Keep exactly these structural choices. In formulas,
\[
 W=v^\kappa\Omega=1,\qquad
 (\lambda\partial_\lambda+\mathscr L-2\kappa)H_*=\mathcal F,\qquad
 H_*(a_0)=0,\qquad
 X^\circ_{AB}=(H_*)_{C(A}(g_0^{-1})^{CD}\gamma_{B)D} .           \tag{3}
\]
Here \(X^\circ=\Omega^{-1}\hat\chi\) is the physical trace-free second fundamental form for the affine \(L\). The symmetrization is the average. Its \(\gamma\)-trace vanishes identically and its value at \(\gamma=g_0\) is exactly the input trace-free tensor. The bracket's constant value is forced by (2): if the old profile converges with one angular derivative, \(\lambda\partial_\lambda H_*\) has a limit by the constant bracket condition and must vanish in the limit (otherwise the profile diverges logarithmically at a test component). The equation therefore yields exactly \(\mathcal F\) at the corner. Equivalently one can use GC-016a when agreement of the homogeneous traces is initially given only for \(r\le r_*\), propagating them by the regular front transports to the old corner. The existence, regularity and trace of the actual imposed profile follow from GC-017c (12)–(15) and GC-027a, via the decaying frozen flow. A literal uniform small bound at every \(\lambda\) from RSR line 2378 is neither needed nor asserted. Neither the constant bracket nor its terminal value is implied by the bare existential exterior theorem. The terminal value is explicitly **chosen in the source construction**, and in (3) it is unchanged.

On \(u=-1\), \(y=v^{1-2\kappa}/(1-2\kappa)\) is the affine increment from the front since \(W=1\). Put \(M_A{}^C=(H_*)_{AB}g_0^{BC}\), \(\Xi_{AB}=M_{(A}{}^C\gamma_{B)C}\). The exact metric and scalar evolution is simply
\[
 \gamma_y=\theta\gamma+2\Xi,\qquad \theta_y=-\theta^2/2-|\Xi|_\gamma^2,
 \qquad (\gamma,\theta)|_{0}=(g_0,C).                             \tag{4}
\]
This follows from the definition of \(X\) and affine Raychaudhuri. It agrees with RSR lines 2480–86. It uses the affine derivative \(\partial_y\) in the first term of line 2489, and needs no ambiguous repeated indices in line 2505. If \(\gamma=e^{2p}\hat\gamma\) with \(\det\hat\gamma=\det g_0\), then
\[
 \hat\gamma_y=2 M_{(A}{}^C\hat\gamma_{B)C},\quad
 p_{yy}+p_y^2=-|M_{(A}{}^C\hat\gamma_{B)C}|_{\hat\gamma}^2/2,
 \qquad p(0)=0,\quad p_y(0)=C/2 .
\]
In particular a direct contraction of the fixed-coordinate \(H_*\) against \(\hat\gamma^{-1}\) twice cannot simply replace this squared norm. The remaining ODE solution is unique by (4). On the other initial sheet \(y=0\) use \(r^2g_0,\ B/r,\ \Omega_y=v^\kappa\Omega=r^\kappa\), so the normalized lapse \(W=(v/r)^\kappa\Omega=1\), with corner torsion \(\eta_0\), so the torsion constraint is exactly (2).

The old vertex labels are a **fixed angle-only** reparametrization. In the first prescription pull all unprimed quantities back by the true \(\Theta\) before using the chart. In the second use the conformal chart and let \(\xi\mapsto\Theta(\xi)\) be the ray's starting label in it. All equations (1)–(4), including the endpoint of (3), commute with this reparametrization. The equality of the fields on the affine front is the output of the actual fixed-point and transverse matching arguments. No frame comparison involves choosing a new ray angle separately at each cut.

## GC-028d. Shifted physical sheet and complete marked data

The old wedge of GC-010, GC-018 covers \(-1\le u<0,\ 0\le v\le a_0,\ v/(-u)\le a_0^{-1}\), through its regular endpoints by one-sided limits or slight extension. For \(a_0<1/100,\ r_*=a_0^2\), all the spatial face \(u=-v,\ 0<v\le48r_*\) and its relative regular collars are inside, since \(48r_*<a_0/2\). This larger auxiliary ball is part of the **near** construction, even though the final physical restriction is \(u\ge-r_*\). The physical design cone is exactly \(u=-r_*\). On it the original solution is kept all the way from its true vertex through \(0\le v\le a_0\), including the whole overlap \(a_0/2\le v\le a_0\) of RSR line 3773. Even the upper endpoint has ratio \(a_0^{-1}\). No far theorem is needed to provide this segment.

Let \(\omega\) denote the old angular label as selected in §c. Thus \(\omega=\xi\) in prescription 1 and \(\omega=\Theta(\xi)\) in prescription 2. Define shifted angles \(P(u,v,\omega)\) by
\[
 (\partial_u+b)P=0,\qquad P(-v,v,\omega)=\omega .
\]
This is exactly the change at RSR lines 3681–87. Every incoming characteristic used on the overlap travels within \(1\le v/r\le1/a_0\) and \(r\ge r_*\), with regular high mixed bounds on this compact interval. The shifted outgoing vector is \(D_o=\partial_v+b^o\) where \(b^o=\partial_vP\circ P^{-1}\) and \(b^o|_{u=-v}=-b\). The metric is \(-4\Omega^2du\,dv+\gamma^o_{AB}(dP^A-b^{oA}dv)(dP^B-b^{oB}dv)\) in symmetric notation. Thus \(g_{vA}=-b^o_A,\ g_{vv}=|b^o|^2\), directly fixing the two signs in RSR lines 3718–19. Also \([\Omega e_3,\Omega e_4]=(\partial_u b^o)\cdot\partial_P\), so the angular projection of \([e_3,e_4]\) involves \(\Omega^{-2}\) as well. The propagation \(\partial_u b^o=4\Omega^2\zeta^\sharp\) at line 3691 is correct. The shift change, its inverse and the old fields through the overlap differ from the corresponding flat model by \(O_{\gamma,a_0}(\epsilon)\) in all chosen mixed orders, by the lower quantitative estimates of GC-027, the consistency cancellation there and ordinary differentiated transport on a fixed compact interval. A fixed angle map in these estimates also differs from the identity by \(O_\gamma(\epsilon)\) at the required lower orders.

Write \(\Lambda=s/r_*\) for the marked affine parameter after the common dilation, with \(s\) physical length from the old vertex. There is no additional boost. Indeed the proper centre time is \(-2\rho\) and \(u=-\rho\). The unit normalized ray direction at the vertex is \(K=T+\xi\), so \(g(K,\partial_u p)=-2\). The same pairing with the generator variation remains constant along the ray by differentiation, even across the joined front. Since \(-2\nabla u\) has precisely this pairing, \(K=-2\nabla u\) on the ray. Hence on the unshifted portion
\[
 s_H=r_*\Lambda_H=\int_{-r_*}^{0}\Omega^2(-r_*,w,\omega)\,dw,
 \qquad s=s_H+\int_0^v \Omega^2(-r_*,w,\omega)\,dw .
\]
The interior integral uses the actual opposite optical coordinate of GC-027g. It may equally be defined as the normalized length to the front, which is intrinsic. The power-coordinate change preserves \(\Omega^2dv\). The controlled regular crossing and its marking give \(s=r_*+v+O_{\gamma,a_0}(\epsilon)\) on its compact collar in the chosen lower mixed orders.

For the whole remaining old sheet define \(\Psi_v(\xi)\) by its overlap values \(P(-r_*,v,\omega)\), continued by the outgoing shift. Then
\[
 \partial_v\Psi_v=b^o(v,\Psi_v),\qquad
 l:=\partial_v s=\Omega^2(v,\Psi_v),\qquad
 \Psi_v^*\gamma^o=R^2 c,\qquad \det_q c=1 .
\]
Here the angular pullback at fixed \(v\) uses the marked unit sphere. Since \(-2\nabla u=\Omega^{-2}D_o\), the vector \(e_4=\Omega^{-1}D_o\) has nonaffinity \(e_4\log\Omega\), so
\[
 \omega_{\rm Ric}=-\tfrac12\Omega^{-1}D_o\log\Omega.
\]
This restores the coefficient at RSR line 3741 in the convention of lines 498,663,4278 and the Raychaudhuri equation at line 3745. In marked variables the invariant equation is
\[
 R_{vv}-\partial_v(\log l)R_v+
                    \tfrac18\operatorname{tr}[(c^{-1}c_v)^2]R=0. \tag{5}
\]
Indeed the affine shape endomorphism has trace \(2R_s/R\) and trace-free part \(c^{-1}c_s/2\). The two initial values \(R,R_v\) in (5) are the actual ones on the overlap. The two inconsistent versions of \(\omega_{\rm Ric}\) with the same Raychaudhuri equation would force \(D_o\log\Omega=0\) wherever the expansion is positive. General shifted profiles impose no such condition.

In either prescription make the **same rule** for the free continuation as in GC-024d, applied to that prescription's actual overlap. To see exactly which inputs are needed there, extend the logarithms of \(c,l\) and the small displacement of \(\Psi_v\) to their model values near \(1/2\) by bounded extension with cutoff. Equation (5) gives \((R_1,A_1)=(R(1/2),R_v(1/2))\) close to \((1/2+r_*,1)\). On \([1/2,1]\) use the mean-zero potential \(f\) and interpolated diffeomorphisms of GC-024d, with \(\Psi_\infty=\exp^q\nabla f,\ \Psi_\infty^*dA_q=J\,dA_q\) in area-form notation, and final \(c_\infty=J^{-1}\Psi_\infty^*q\). The derivative of \(R_v(1)=A\) in \(f\) at zero vanishes by the quadratic term in (5), while the derivative of \(J\) is \(\Delta_q\). The mean-zero inverse therefore yields \(J=A^2/\langle A^2\rangle\), with \(H^{m+2}\) potential for \(H^m\) data. The small lapse bump on \((5/4,7/4)\) in GC-024d then enforces \(R=\sqrt J(\alpha v+r_*)\) for \(v\ge2\), with \(\alpha=\sqrt{\langle A^2\rangle}\). The actual shifted metric is \((\alpha v+r_*)^2q\) there. Dividing the computed metric by \(P_0(v)^2\), where \(P_0=1\) through the overlap and \(P_0=\alpha v+r_*\) for \(v\ge2\), gives exactly a raw representative equal to the old metric throughout the overlap and to \(q\) on the tail. Here \(P_0\) is only this chosen scalar, unrelated to the front connection coefficient. The shifted lapse and shift are \(1,0\) there. Thus RSR lines 3773–75 are met for this chosen free input. The differentiated quantities in line 3779 vanish on the tail and obey the required smallness on the compact interval by the regular mixed bounds, allowing two more \(v\) derivatives for curvature. No uniform unweighted bound on a growing physical metric with round contractions as in line 3753 is used.

Since \(s=v+r_*d(\xi)\) on this tail, the **marked** area density is \(R/r_*=A\Lambda+A(1/\alpha-d)\), with \(A=\alpha\sqrt J>0\); \(c_\infty\) need not be round. The mixed-order smallness and \(C^{87},C^{86}\) marked bounds through any fixed dilated compact interval, e.g. \(L_b+2\) with \(L_b=3/r_*+4\), follow exactly as in GC-024d. The same reasoning with a separately fixed profile requires its own verified bounds, but the whole-data identity is independent of choosing this special tail.

For any second realization with the same actual earlier piece and shifted **free** input, \(P\) on the overlap is the same, so the ODEs determine the same \(\Psi_v,s\) for every finite \(v\). The determinant-normalized pullback of the same raw representative fixes \(c\), independently of its scalar multiplier. Equation (5) fixes the same \(R\). Angular derivatives of the change of cuts \(v=v(\Lambda,\xi)\) add only radical directions to the induced metric. The entire induced metric in the fixed \((\Lambda,\xi)\) marking therefore agrees exactly. This proves the equality needed by MS-R4, including finite cuts far beyond the compact interval of the gluing. The earlier piece itself agrees by construction or by the stronger structural comparison in GC-024c. Full comparison of later classical developments additionally uses the collared regularity and causal hypotheses of GC-024e. On the old positive-\(v\) double-null product, every past curve from an interior point remains until it hits a data face inside \(-r_*\le u\le u_p<0,\ 0<-u_p\le -u\le v\le v_p\). Monotonicity of \(u,v\) and the angular causal speed bound by \(C_p(|\dot u|+|\dot v|)\) give a single endpoint there. The only possible past faces are \(u=-r_*\), \(v=-u\), and their corner. Maximality is a separate condition for surjectivity. Equality of prescribed marked data alone does not imply maximality or uniqueness through a rough crossing.


## GC-028e. Canonical gauge for compact mixed-rectangle comparison

Assume the MS-R1 limit in the future of the spatial face with its ordinary \(C^{10}\) regularity on closed finite regular collars, and use the old positive optical coordinate \(v\) (dilated as needed) on its outgoing cone. The condition is the **actual** \(v\)-clock of §d at every finite cut, not the clock \(\Lambda-1\) outside the initial collar. The near optical coordinate agrees at the spatial face by its prescription and the local eikonal equation. In fact on the face \(v=-u\) its restriction is the original \(v\), so the future ingoing null normal with this spatial restriction is uniquely determined by the choice of sign. The nearby eikonal flow therefore agrees with the old one. The interior and exterior clocks on the cone agree on a common regular open interval. Beyond the shift change, keeping the old \(v\) makes \(\Lambda=v/r_*+d(\xi)\) on the far tail of GC-024d, with derivative unchanged and zero physical nonaffinity there. A constant rescaling of units at the conformal join does not introduce an angular derivative in this affine derivative. The inverse \(v=v(\Lambda,\xi)\) is strictly increasing on every generator. For a prescribed alternative profile the analogous statement requires its own verified clock bounds.

Suppose the emitted cones from the spatial collar supply the full outgoing optical product \(u=-\rho,\ v>0,\ \omega\in S^2\) in the regular later portion, with the level \(u=-r_*\) exactly the boundary cone. Here \(\omega\) is the original outgoing Lie label, transported along the rays, taken in the same fixed sphere chart on both sides of the intended comparison. In case 2 this means either using the conformal labels on both sides or pulling both back to \(\xi\) using the same fixed \(\Theta\). The angles in the parallel gauge or the shifted outgoing gauge are **not** used directly as those Lie labels. On the whole regular exterior the metric in the resulting product is necessarily
\[
 g=-2\Omega^2(du\otimes dv+dv\otimes du)
       +\gamma_{AB}(d\omega^A-b^Adu)(d\omega^B-b^Bdu).
\]
Indeed \(\partial_v\) is along the outgoing null normal and orthogonal to the cut. The two optical equations and completion of the square then give this form. In the affine chart \(K=-2\nabla u=\Omega^{-2}\partial_v\) is the actual marked tangent on the boundary as shown in §d. For example equality at any regular point in the earlier segment determines that normalization on the rest of the generator by the affine equation. The physical \(u,v\) here are both old undilated units, so its lapse satisfies \(\Omega^2=ds/dv\), or equivalently \(\Omega^2=d\Lambda/d(v/r_*)\). Equality of metric data on the left boundary in this comparison therefore includes the lapse, even after the old shifted angle change. There is no assumption that the affine clock alone fixes an arbitrary continuation of a nonaffine coordinate.

For a point \((u_p,v_p)\) in the retained physical bounded-ratio wedge with \(v_p>0,\ -r_*\le u_p<0\), use
\[
 [-r_*,u_p]\times[c,v_p]\times S^2,\qquad
                 0<c<\min(v_p,-u_p).
\]
The entire rectangle is in the old wedge by monotonicity of \(v/(-u)\). It lies in the new exterior product as well, taking its earlier portion from the original spacetime. At \(v=c\) the whole segment is strictly earlier, so \(b,\gamma,\Omega\) agree there, as does the corner torsion by a common regular neighborhood. At \(u=-r_*\) the prescribed \(\gamma,\Omega\) agree by §d and the preceding calculation, all the way through the genuine overlap. The lapse on each compact rectangle has a positive lower bound and the angular metric is uniformly positive definite. No point lies on a singular characteristic or at the puncture. Thus these are precisely the face data of GC-001, not just an equality of induced degenerate tensors lacking a lapse.

For the regularity threshold, a parallel-chart \(C^{10}\) metric is sufficient. In coordinates \((y,v,\vartheta)\) where \(N=-2\nabla v=\partial_y\), the Hamiltonian for \(y=F(v,\vartheta)\) is the metric expression
\[
      F_v=-g^{yy}+2g^{yA}F_A-g^{AB}F_AF_B
                      \quad\text{at }y=F .
\]
The same identity holds in the \(x\)-chart and conformal metric since \(N=-2\bar\nabla x\). It avoids a regularity loss from writing a separately propagated frame. The characteristic ODE uses first derivatives of the Hamiltonian. Starting in the regular collar with the ample fixed order, both the flow and the projected generator marking are \(C^9\) on compact regular ranges, including the parameter \(\rho\). At the optical join the charts are related by the actual regular collar isometry. A \(C^2\) isometry between \(C^{10}\) metrics is \(C^{11}\) by the transformation equation for the Christoffels. Thus the same threshold suffices across the join. With the invertibility of the graph projection and \(\partial_\rho F\ne0\), the resulting change and inverse are \(C^9\), the transformed metric \(C^8\) and the Ricci coefficients \(C^7\). In particular the angular \(H^7\) requirement of GC-001 is met, including one-sided values at the boundary. Applying it on each of the rectangles proves exact coincidence with the old canonical auxiliary spacetime throughout the bounded-ratio wedge, including regular endpoints by continuity. This proof compares only common gauges on strictly regular finite rectangles. It neither identifies two different prescribed profiles nor applies a classical comparison theorem across the rough front.


## GC-028f. Verification of the product used in §e

This gives the remaining application details of GC-026c on the future side, including the compactified slab. Use the dilated units \(r_*=1\) in this subsection. Denote the desired old outgoing levels by \(U=-\rho\), \(0<\rho\le1\). In the near future chart write \(v\) for the given positive optical parameter and \(y\) for the affine coordinate with \(y=-v\) on the spatial face, \(u=y-f\) for its front-shifted value. The old \(U\) is not identified with this \(u\). Use the smooth **relative** collar of the spatial face, including the extended corner, and the inherited optical identification just established. The old labels on this collar exist at every scale by the actual old auxiliary wedge and the ordinary local Cauchy uniqueness there. Take \(h>0\) fixed small with the whole strip \(1\le v/\rho\le1+2h\) inside that collar for the graphs, and \(1+2h<V_0\) inside the near chart. The bounds with an order reserve on that collar are scaled \(C^j\) perturbations of the flat identification. The restriction to \(\rho\le1\) is made only after using the corner collar. The boundary \(C\) on the retained regular portion is precisely the ray family \(U=-1\) there.

Launch at \(v_i=(1+h)\rho\). The graph \(u=F_\rho(v,\vartheta)\) at \(v_i\) has
\[
 F_\rho=-\rho+O(e\rho),\qquad
 \partial_\rho F_\rho|_v=-1+O(e),\qquad
 \|d_\vartheta\log(-F_\rho)\|_{C^1}\le C e .
\]
These follow by the regular collar bounds at the model ratio, with the derivative at **fixed** \(v\). In particular \(w_i=|F_\rho|/v_i\le c_1<1\) with strict margin fixed before \(e\). GC-026c applies with \(t=\log(v/v_i)\) and gives through the join
\[
 w_i e^{-(1+Ce)t}\le w\le w_i e^{-(1-Ce)t},\qquad
   R=|d\log(-F_\rho)|+|\nabla d\log(-F_\rho)|\le C e\,e^{t/32}.    \tag{6}
\]
The \(w_i\) here are read along the characteristics, with a common positive lower bound. For \(v<1\), the spatial face is at \(-v-f\) with \(|f|/v=O(e)\); the strict upper margin on \(w\) excludes contact. For \(v\ge1\) the other boundary is the actual outward null graph of \(C\), initially below every graph with \(\rho<1\). This strict order holds at a launch with \(v_i>1\) by the old common collar, and at \(v=1\) for a graph already launched by the spatial bound. On a compact regular band the difference of two classical graph solutions obeys a scalar transport equation with bounded zero-order coefficient by interpolation of their arguments in the same Hamiltonian. Before their first contact the intermediate values of the transverse coordinate lie in the allowed graph domain, and all derivatives are bounded near that boundary since it is regular. Strict order persists, excluding a first contact. At \(\rho=1\) the actual graph is used directly and coincides by regular characteristic uniqueness. At fixed \(v\), the derivative \(\partial_\rho F_\rho\) obeys the linearized graph transport, so remains strictly negative at every finite point, including by a one-sided variation at the boundary. Bounds (6) exclude a finite projection caustic by GC-026c. These arguments provide the barriers needed for that continuation, without assuming an extension beyond the omitted front.

On the outer part write \(x=1-V_0/v\), and use the compactified metric and \(u\) in MS-5 units. At the join the front-subtracted \(u\) is the old \(u\) divided by \(V_0\), and the angle change is a fixed regular sphere map, independent of \(u\), since both charts transport along the same incoming generators. It has bounded \(C^2\) norm and inverse. Thus for \(t_0=\log(V_0/v_i)\) the outer initial graph has
\[
 c e^{-(1+Ce)t_0}\le w_0=|F_\rho(0)|\le C e^{-(1-Ce)t_0},
 \qquad R_0\le C e\,e^{t_0/32}.
\]
Here the unitalicized constants \(c,C>0\) in front of exponentials are independent of the small geometry bound \(e\).

In this chart put \(w=|u|,\ \psi=\log w,\ A=a/u,\ B=b,\ G=c_i/u,\ D=E\), using \(G\) for the screen-vector coefficient, and \(p=d\psi\). The graph equation is
\[
                \psi_x=A-Bp+w|G-Dp|^2 .
\]
Exactly the lower coefficient bounds of GC-026c hold, now on a bounded \(x\)-interval. Explicitly \(A,B,G=O(e),\ D=O(1)\) with two angular or logarithmic derivatives, and
\[
                 \partial_\psi^j(A,B)=O(e w^{2/3}),\qquad j=1,2 . \tag{7}
\]
To check the gain, in MS-5b–c the regular conformal frame has \(N=\partial_u,\ \bar R=\Omega d+\bar g\owedge S,\ S_{aN}=0\). Consequently \(\bar R_{LNNL}\) and \(\bar R_{LNNi}\) receive **no** Schouten contribution. The \(N h_L,N h_i\) equations use only curvature of indices two and one, hence give the \(O(e(1+w^{-1/3}))\) bounds by step 7 of MS-5c. The same estimates hold after the low angular derivatives. Further \(Nc_i=-h_i-n_{ij}c_j,\ NE_i=-n_{ij}E_j,\ n=O(1+e w^{-1/6})\). Integrate \(Na=-h_L+2h_i c_i,\ Nb=2h_i E_i\) from \(a(0)=0\) to obtain (7) exactly as in (10) of GC-026c. This uses the limit of \(Na\) and the integrable \(N^2a\) bound from the negative side. The regular outer collar away from the front uses the ordinary estimates. No inverse vanishing power of the compactification factor occurs.

Along the angular characteristics the same Hessian computation as (12) of GC-026c gives
\[
 \left|\frac{d}{dx}\log w\right|\le C e+C w(e+R)^2,\qquad
 \frac{d}{dx} R\le C e(1+R)+ C w^{2/3}(e+R)^2(1+R)^2 .
\]
The missing \(-1\) in the logarithmic equation here is intentional. On \(0\le x<1\) bootstrap \(w\le C_1 e^{-t_0/2},\, R\le M e\,e^{t_0/32}\), with \(C_1\) larger than twice its starting constant. The first inequality gives \(w/w_0\) between \(\exp(\pm C_M e)\) along a characteristic, improving the first bootstrap. In the second inequality the last term costs at most \(C_M e^2\exp(-t_0/3+4t_0/32)\) on the entire finite interval. Gronwall, first choosing \(M\) large and then \(e\) small, improves the second bootstrap. This is uniform even though \(R_0\) alone need not be uniformly bounded as \(\rho\) decreases. The same order barrier with the actual null graph \(C\), the derivative sign by the linearized equation and the noncaustic projection argument on compact regular segments complete the continuation. Every fixed finite \(v\) remains before \(x=1\).

Finally, at each fixed near \(v<1\), the label \(\rho=v\) is the spatial boundary graph. For \(v\ge1\) it is replaced by \(\rho=1\) and the \(C\) graph. The short launch sections are already present in the regular collar. The ordered family has \(F_\rho\to0\) uniformly at each fixed \(v\) as \(\rho\downarrow0\), by (6) and the outer estimate. Strict pointwise monotonicity and continuity therefore cover all intermediate values exactly once. At fixed \(\rho\), the angular characteristic projection and the initial regular marking give a diffeomorphism on every finite cut. This proves precisely the full regular optical product used in §e. It makes no assertion of a uniform angular Jacobian for the limiting singular level \(\rho=0\), which is excluded.


## GC-028g. Scope of the SR conformal angle change

The direction map used here is a fixed \(H^j\) diffeomorphism, close to the identity by MS-7e at all needed lower orders. In the second prescription it gives exactly the geometric pullback identities in SR lines 5998–99: the map from the conformal labels to the original vertex labels is \(\Theta^{-1}\), the metric pullback is \(e^{2\varphi}q\), and the round curl of the transformed shift is that of \(Z_*\). Its constant extension in both null parameters preserves the double-null form and dilation law. These properties suffice for the geometric identification, literal normalized RSR tuple and induced literal finite Sobolev seeds. The technical SR definition at lines 5977 and 5996–99 also mentions a **single autonomous time-one flow** and a solution produced by that paper's own theorem. Neither is a consequence of having a near-identity diffeomorphism satisfying the two tensor identities. A regular time-dependent flow is immediate by the small isotopy \(\exp^q(\tau\log^q\Theta^{-1})\) in pointwise exponential notation. No autonomous embedding of that isotopy, or identification with a particular choice of witness in the other construction, is inferred here.

