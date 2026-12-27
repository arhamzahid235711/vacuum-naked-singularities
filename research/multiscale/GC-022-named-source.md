# GC-022. Exact comparison with the named SR/RSR source

**Scope and status.** This checks which *identities* are justified by the two theorem statements, by the geometry of the construction, or only by an extra datum. The source is SR arXiv:2204.09891 and RSR arXiv:1912.08478v2, with line numbers in the local files `sr/sr.tex` and `rsr/rsr.tex`. I checked the journal metadata for the latter (Annals, DOI 10.4007/annals.2023.198.1.3). OpenAlex links only the arXiv full text, and I could not read the publisher PDF. All observations about particular displayed coefficients refer to the arXiv versions. GC-016a already proves the implication from a weaker, forcing-independent profile law plus the junction to the geometric prescription. GC-020 addresses a different issue, calibration of the intrinsic four-tuple. Neither of those arguments needs to be repeated.

**Findings.**

* The explicit geometric gluing statement in SR §18 does give the same affine junction in the indicated marking, after the constant dilation and angular identification. The abstract existence statements alone do not prescribe the earlier outgoing free profile, the auxiliary pre-truncation, or a controlled choice of the complete outgoing data.
* If one assumes the geometric solution produced by the source construction, with its *structural* characteristic prescriptions and estimates, the two corner forcing coefficients are forced without using the suspect numerical values. Its earlier piece and controlled full cone are covered by the longer variant. On these hypotheses one can take the actual pre-existing spacetime for comparison. The globally marked equality uses MS-R4 and the relevant maximality class.
* No nontrivial glued member can satisfy all the printed arXiv prescriptions literally. The issue goes beyond an estimate with an unknown constant. Section b gives the short contradiction. The existence of a specific earlier published member with corrected geometric data should be distinguished from construction here of actual solutions in that geometric class.
* Even with the numerical corrections, (F) is a distinct completion. Section d proves this for the small terminal-zero axial family by testing a genuine first-order shear on a regular interval. The longer variant is the relevant one for the original construction. Section e records a freedom in the local vacuum data that cannot be removed by the junction.

## GC-022a. What the geometric statements say

Use \(r=-u\), \(\lambda=v/r\) for the **old ratio**, \(a_0=\underline v\), \(r_*=a_0^2\), and \(\Lambda\) for the **vertex affine clock in dilated units**. The notation in MS-4F is \(\lambda=\Lambda\). I take \(a_0\) fixed sufficiently small in the parameter order of GC-017e. The extension \(-1\le u\le-r_*\) of the old outgoing coordinate is auxiliary.

1. SR lines 194–229, 232–261 (Theorems 1.1–1.3) give the self-similar interior, regular centre and lapse-renormalized interior regularity, an exterior with an asymptotically flat outgoing sheet, and existence of a glued spacetime by a suitable identification. The glued metric is \(C^{1,s}_{\hat v}C^N_{u,\theta}\) in *a suitable chart*. The corner mass and incoming shear conditions and the global causal conclusions are stated. This alone does not specify that a prescribed identification of every \(u\)-cut is the one used, nor any specific free conformal data on the outgoing sheet at positive \(v\). RSR lines 193–232 (Theorem 1) give a double-null product after truncation, regularity, the three homogeneous fields at its null edge, mass and incoming shear, asymptotic flatness and incompleteness. In particular the three homogeneous fields in that theorem do not specify any outgoing characteristic strip. The theorem is existential.
2. The explicit statement at SR lines 6495–6500 (Theorem 18.1) is stronger. The \((u,\theta)\) on the interior come from the angular change in lines 5974–86, constant in both null coordinates. The prescribed exterior is the one associated to the indicated four-tuple with \(W_0=1\). The identification in lapse-renormalized coordinates uses the same \(u,\theta\) at \(\hat v=0\). Here one reads the reversed interval printed as \((0,-1]\) in increasing order, and the third tuple entry \(2\Omega\underline\omega\) at \(u=-1,v=0\), or equivalently \(2r\Omega\underline\omega\) at any boundary cut. The definition of the affine coordinate at lines 6426–29 is
\[
       z=\hat v=\int_0^v\Omega^2(u,w,\theta)\,dw.
\]
The same formula works on the positive side. It is invariant under any monotone reparametrization \(v'=f(v)\) with the corresponding lapse change. In particular the power variable \(v^{1-2\kappa}/(1-2\kappa)\) used to impose characteristic data is generally different from \(z\). Omitting the constant denominator in the power variable rescales the associated lapse. The exterior is not being assumed self-similar off the edge.
3. Dilate \(u,v,z\) by \(r_*^{-1}\) and the metric by \(r_*^{-2}\), on both sides. The equality of \(z\)-jets in the fixed marking is preserved and \(u=-r_*\) becomes \(U=-1\). The interior extends to this sheet by homothety. On it the outgoing null affine field in the undilated metric is \(\partial_z=\Omega^{-2}\partial_v\), fixed by the marked \(u\) and the metric. This follows also from \(g_{zu}=-2,\ g_{zA}=g_{zz}=0\). The original angular map is undone when using the vertex directions. With the normalized axis and the original clock of GC-017e, \(\Lambda=\Lambda_H(\xi)+z/r_*\) on the exterior sheet, with the old \(z\) evaluated at \(u=-r_*\). There is no residual angular boost in this formula. This uses the actual identification in item 2. A general C¹ identification without checking the cut values and scaling of \(u\) does not by itself identify the marked clocks.
4. The actual pre-truncation occurs in the *proof* of RSR. Proposition 5.4 at lines 2437–69 gives the old \(-1\le u<0\) near both initial faces and the full old corner prescriptions. Theorems 6.1, 7.1 at lines 2531, 3380, and the definition of the shift-change region at lines 3660ff supply the bounded-ratio region through \(\lambda<a_0^{-1},v<a_0\). The restriction of the outgoing sheet to \(u=-r_*\), the overlap retained through \(v=a_0\) and new profile are at lines 3733–79. The final truncation is explicit at lines 4312–18. Thus *if this actual construction is available*, every point of the larger spatial ball through dilated \(V_R=48\) on \(U+V_R=0\) has a full regular collar, with \(r\le48a_0^2<a_0\), \(\lambda=1\). On the earlier exterior part through this face the ratio is at most one. These margins do not follow by restricting the double-null product in RSR Theorem 1, since after truncation it has \(r\le r_*\). Corrected characteristic prescriptions allow the pre-truncation to be independently constructed by GC-010 and GC-018. Exact agreement on the retained common near region then requires the same old data or a separate identification of the old solution. Extending backwards in the old \(u\) at fixed positive \(v\) is not the usual future characteristic initial-value problem.
5. The local regularity and boundary limits in the hypotheses of GC-016a are the ones in RSR Proposition 5.4 (1)–(3), given enough angular orders, plus the positive-\(v\) classical solution. The original scaled high radial smallness estimates need GC-010 or another argument, not just the assertions of angular estimates in the two region theorems. The \(C^{1,s}\) statements alone also do not give \(L^1\) second transverse derivatives. For instance \(f'(x)=x^a\sin(x^{-a})\) on \(x>0\), extended by zero at 0, is Hölder of some positive exponent for \(a>0\) but has infinite variation at 0. To see the modulus, split a short interval of length \(h\) according as its left endpoint is below or above \(h^{1/(a+1)}\). Use the pointwise bound in the first case and the derivative bound \(O(1/x)\) in the second. The variation follows from the successive extrema of size comparable to \(1/n\). The derivative input in GC-017d, or the analogous verified conormal asymptotics, removes this distinction for the constructed references.


## GC-022b. Forced coefficients and genuine incompatibility if read literally

Write \(S B=\nabla\widehat\otimes B=\mathcal L_B g_0-(\operatorname{div}_0B)g_0\), where \(\widehat\otimes\) is unhalved (RSR lines 554–55 and SR lines 637–38). At \(u=-1\) put \(\widehat Y_0=S B/2,\ d=\operatorname{div}_0 B\) in this section. Necessary equalities at the corner in the \(W_0=1\) exterior gauge are
\[
\begin{split}
 &\mu_0=-2+d,\qquad 2P_0=\kappa,\qquad
 d-Bd=d^2/2+|S B|^2/4-4\kappa+2\kappa d,\\
 &(2-d)\eta_0-\mathcal L_B\eta_0
       =\tfrac12\operatorname{div}_0 S B-\tfrac12\,d_\theta d,\\
 &B C_0+(-1+d-2\kappa)C_0
       =-2K_0+2\operatorname{div}_0\eta_0+2|\eta_0|^2,\\
 &(\mathscr L_{g_0,B}-2\kappa)H_0
       =\nabla_0\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0
           -\tfrac14 C_0 S B.                                      \tag{1}
\end{split}
\]
The geometric shift is \(b=B/r\) contravariantly and \(b_A=r B_A\) covariantly. This agrees with the actual boundary sign in RSR Proposition 5.4(3) but gives the opposite sign to \(u^{-1}B\) in its proof. In RSR Theorem 1 the unspecified covector denoted \(\tilde b_A\) in \(u\tilde b_A\) is then \(-B_A\).

The junction reads off the corresponding six fields. In the affine chart the three variable components are \(\gamma_{AB},\ 2z_A-b_A,\ 4z_u+|b|^2\), where \(z_A,z_u\) denote derivatives at fixed old \(v\) prior to change of variables. Their transverse derivatives are
\[
       2\Omega^{-1}\chi_{AB},\qquad
       4\eta_A-b^B\partial_z\gamma_{AB},\qquad
       -16\Omega\underline\omega-8 b^A\eta_A+b^A b^B\partial_z\gamma_{AB}.
\]
In particular in the second line at SR lines 6479ff the final \(b\partial_z\gamma\) coefficient is \(-1\), not \(-1/4\). The two old derivatives of \(z\) tend to zero using the asymptotic integrability at the edge. Equations (1) follow by the incoming vacuum boundary transports on the homogeneous segment. They also follow from SR lines 6008–16 for the first two and the structure equations verified in GC-017b–c. The factor on the left of the shear equation is \(-4P_0\), because each of transport of the shear and differentiation of \(\Omega^{-1}\) gives \(+2P_0 H\) on the right. Accordingly both \(+4P\) terms on the left at SR lines 6409, 6414 need the opposite sign. This leaves the \(-C_0 S B/4\) term as given by the first of those displays.

For the source construction assume (i) the homogeneous incoming fields throughout the pre-truncation, (ii) \(W=1\) on old \(u=-1\), (iii) the coordinate shear prescription in RSR Proposition 5.4(4) with a terminal-zero profile satisfying
\[
       \partial_\lambda\left[(\lambda\partial_\lambda+
                          \mathscr L_{g_0,B}-2\kappa)H_*\right]=0
       \quad\text{on }0<\lambda\le a_0,                              \tag{2}
\]
and the trace regularity and affine junction of §a. By GC-016a the stationary fields of (1) extend all the way back to old \(u=-1\), even though the matching was given only on \(r\le r_*\). The constant bracket in (2) must be the last right side of (1). Thus the actual old data are uniquely fixed by these weaker structural assumptions, the junction and the tuple. The terminal value and (2) fix the profile by linear evolution, the Raychaudhuri and metric equations fix the remaining initial data, and the fixed-gauge uniqueness of GC-001 applies to overlapping lower rectangles in the angular class. For this last statement use the regularized power coordinate \(w=v^{1-2\kappa}/(1-2\kappa)\) and lapse \(v^\kappa\Omega\). Bounds on its pure derivative are not obtained merely by bounding \(v\Omega\omega\). When needed they follow by integrating \(D_B\log W=\kappa-2P\) from \(u=-1\), after differentiation in \(w\) on compact pre-truncation strips. The right side uses \(\partial_w P,\partial_w B\) given by outgoing transport with bounded geometric factors there and one extra angular derivative of \(W\), as in GC-010 and GC-016. For a fixed seed these compact-strip bounds may depend on the seed.

There is a short obstruction to retaining all the formulas literally. RSR Lemma 5.1 at line 2324 has \(\operatorname{div}_0 S B\) in place of \(\operatorname{div}_0 S B/2\). Comparing it to (1) and pairing the difference with \(B\) on the closed sphere gives
\[
        0=\int B\cdot\operatorname{div}_0 S B
                    =-\tfrac12\int |S B|^2 .
\]
This contradicts nontrivial incoming twist. Independently, RSR Lemma 5.3 at line 2368 has \(-C_0 S B/2\) in place of \(-C_0 S B/4\). With geometric corner torsion, compatibility and positive \(C_0\) it too forces \(S B=0\). Symmetrizing the prescribed shear against the cut metric cannot change this conclusion. At the corner the coefficient map is the identity and the limit has no factor of two. These are contradictions with simultaneous literal assumptions on the *constructed* data. They do not disprove the abstract geometric existence theorem. Equation (2) retains exactly the part independent of both printed forcing terms.

There is also a separate elementary issue with the printed fine-tuning ansatz of SR line 6188. Its upper integration endpoint is \(0\), producing only a constant multiple of the Killing field \(\partial_\phi\), plus the \(O(\epsilon^{M_0})\) error. In the conformal marking of SR lines 5990–6000, the round curl of \(B\) is that of this \(z\). With the \(O_\gamma(\epsilon)\) small bounds on \(B\) and \(g_0-q\) and constant \(P_0\), the first line of (1), integrated and then used pointwise, gives \(\operatorname{div}_q B=O_\gamma(\epsilon^2)\) at any required low fixed order. The round Hodge inverse makes \(B\) a rotation up to \(O_\gamma(\epsilon^2)\), whence \(S B=O_\gamma(\epsilon^2)\). This contradicts the asserted twist on the bulk band at this amplitude, and also the later explicit asymptotics with nonconstant primitive at SR lines 6210–18. With upper endpoint \(\theta\) as in that later display this contradiction disappears. It is useful to impose directly the actual geometric twist asymptotics, or to use the raw family, rather than rely on the literal earlier definition. This observation is independent of any issue concerning the proof of SR Proposition 18.1.


## GC-022c. Original regular completion and MS-R4

Here assume a geometric realization as above, with the full pre-truncation. The choice of *regular free data* remains. The overlap in the old characteristic problem is \(a_0/2\le v\le a_0\) on \(u=-r_*\). In the gauge with shift on the outgoing family write \(D_{\rm out}=\partial_v+b^{\rm out}\partial_\theta\). Consistency with vacuum requires
\[
    L_{\rm aff}=\Omega^{-2}D_{\rm out},\qquad
    \omega=-\tfrac12\Omega^{-1}D_{\rm out}\log\Omega,\qquad
    \frac{d\Lambda}{dv}=r_*^{-1}\Omega^2 .
\]
Indeed \(L_{\rm aff}=-2\nabla u\), and the normalized null vector is \(\Omega L_{\rm aff}\). The formula agrees with RSR lines 498, 663 and 4278. At line 3741 the factor \(-1/2\) is omitted. With the Raychaudhuri equation there left unchanged, imposing both versions wherever \({\rm tr}\chi>0\) would force \(D_{\rm out}\log\Omega=0\). No such condition is a consequence of the overlap statement. The geometric constraint should be used consistently. In particular it is the affine equation for \(\phi\) used in UE-006. One should also use the metric itself to compute the signs of the shifted cross term and \(vv\) term, from the displayed shifted gauge at RSR lines 3684–91.

The geometry of the shift change is regular. Use \(u=-v\) as the common initial curve of the angle transport along \(e_3\) (RSR lines 3677–3705). The trajectories reaching the overlap have \(1\le\lambda\le a_0^{-1}\); all those with \(v\) in the closed overlap have \(r\ge r_*>0\). The arbitrarily large *fixed* finite orders of GC-010 give the smallness on this compact regular strip, through the necessary endpoints by including the characteristic data at their regular endpoint or by a smooth slightly longer continuation. The endpoint of the frozen prescription at positive \(a_0\) is an ordinary regular endpoint. One can use one-sided bounds there. Angular and radial derivatives of the angle map and its inverse are estimated by ordinary differentiation of the transport flow. RSR lines 3772–79 allow the raw conformal representative, lapse and shift to be *chosen* to agree on this overlap and to be \((q,1,0)\) for \(v\ge2\). The smooth extension of their normalized logarithms and shifted coefficients in UE-006 makes such a controlled choice, with any required finite order. At the raw metric level the background radial factor may be connected separately to one. It is the affine Raychaudhuri constraint that fixes the physical factor. The angular smallness of the freely chosen raw data alone would not imply the radial bounds. A smooth compact perturbation of the logarithm by \(k^{-3}\sin(k v)\) times a fixed trace-free angular field and a cutoff has small angular and first two radial derivatives, but no uniform high radial smallness, even before changing clocks. The order-zero large-\(v\) terms also need the appropriate normalizations if one uses estimates involving the full physical metric on \(S_v\). The solution in UE-006 uses the rescaled metric on a finite interval and exact zero shear afterwards.

For any *already fixed* source construction with these controlled data, the identity of the entire marked cone for the longer variant follows from the retained geometric solution and the same normalized raw conformal class, shift and lapse on the appended interval. In fact generate the angular labels and \(\Lambda\) by the two ODEs just given and \(d\theta/dv=b^{\rm out}\). Normalize the determinant after pulling back to the generator labels. The normalized class and affine clock then coincide, and the scalar area factors have the same two initial conditions on the common interval and the same linear Raychaudhuri equation. No equality of a repaired cone with this cone is being assumed.

The later past-endpoint requirement of MS-R4 for the original double-null product follows directly. In the old positive-\(v\) coordinates the later open part is \(u>-r_*,\ u<0,\ v>-u\). If a power coordinate is used, this inequality is interpreted with its inverse. On each past causal curve from \((u_p,v_p)\) before its first encounter with the two lower faces one has
\[
       -r_*\le u\le u_p<0,\qquad 0<-u_p\le -u\le v\le v_p.
\]
Both \(u,v\) are monotone. The angular speed in a fixed auxiliary round metric is bounded there by \(C_p(|\dot u|+|\dot v|)\), by the double-null metric and the inequality \(2\sqrt{|\dot u\dot v|}\le|\dot u|+|\dot v|\). Compactness and this estimate supply a single limit in the product chart. Unless there is a first intersection or endpoint on \(u=-r_*\) or \(v=-u\), the curve extends in the later open part. There is no puncture, axis or infinite end in this compact rectangle. The positive-\(v\) regularity asserted up to finite cuts in the product supplies the needed \(C^8\) metric when one starts with sufficient order, and the marking is at least \(C^7\) by the true clock estimates and the preceding ODEs. The common regular crossing germ is obtained by using the *same* pre-truncation there. Thus the extra local and causal comparison conditions of MS-R4 hold on this reading. Maximality for a specified class is a separate condition if an equality rather than the MS-R4 inclusion is intended.

The conclusion about a pre-existing subfamily must be qualified. There is a precise conditional identification with the geometrically prescribed and controlled construction. The structure (2) and terminal value, the actual pre-truncation, and the selected regular profile are more information than the bare global existence and asymptotic conclusions. There is no literal simultaneous solution of all printed data hypotheses from §b. One can use the corrected geometric solution constructed directly, and any separately given solution of that same geometric prescription satisfies the exact comparison. This is different from deriving the selected full data of an otherwise unspecified existential witness.


## GC-022d. A test distinguishing (F) even after the numerical corrections

**Claim.** Take the corrected geometric characteristic prescription discussed in §b for the GC-017 axial family, with fixed \(a_0,\gamma\) and sufficiently small positive amplitude \(\epsilon\). On the design cone \(u=-r_*\) the old pre-truncation has nonzero outgoing shear somewhere in
\[
                   1.1 r_*<v<1.2 r_* .                              \tag{3}
\]
This region must be retained in the original RSR gluing. In the physical vertex marking it lies strictly in the zero-shear region of (F). In particular (F) generally cannot be identified with the earlier RSR completion even if the latter is perfectly controlled. The proof also works whenever the small boundary deviations are \(O(d)\) with \(d^2=o(\epsilon)\), \(W_0=1\), and \(B/\epsilon\) has a nonzero limiting coexact projection of some degree \(\ell\ge2\) with \(S B=O(\epsilon)\) to the requisite finite orders. The variables and frames in the proof are from GC-010.

**A useful estimate with no power loss.** The only power loss \(e=d^{1/4}\) in GC-010 comes from (14). Its first consistency error is actually zero. Write
\[
 J(Y,H)=(Y\cdot H,-Y\wedge H)/2,\qquad
 R_*=R_c+J(\widehat Y_0,H_*)
\]
by GC-010 (7), with \(R_c\) independent of \(\lambda\). By the definition of \(F_0\), the two-dimensional trace-free square identity, and the frozen equation,
\[
 \mathcal D_0\widehat Y_0=-(1+\mu_0+4P_0)\widehat Y_0-F_0,
 \qquad
 \mathcal D_0 H_*=-(1+\mu_0/2-4P_0)H_*+F_{\rm src}
\]
where \(F_{\rm src}\) is the last right side of (1). The metric screen derivative preserves contractions and the area form. Thus all the \(H_*\)-dependent terms of \(D_{B_0}R_*\) are
\[
       -(2+3\mu_0/2)J(\widehat Y_0,H_*)-J(F_0,H_*).
\]
These are exactly the \(H_*\)-dependent terms of the frozen incoming Bianchi equation (RSR lines 570, 572 with the antisymmetric wedge of line 556). The other terms are independent of \(\lambda\). The consistency difference therefore is constant in \(\lambda\) and tends to zero by GC-010 (14). It vanishes identically. The same conclusion for \(Q_0\) was already proved there. In (18) of GC-010 the other forcing terms are all bounded by \(C d\) times the displayed powers, by the term list following that display, since each leader in a Bianchi equation is a curvature leader of size \(O(d)\) after its indicated power is included. The starting curvature bound (13) has the same \(d\). Hence (19)–(25) hold with \(e=d\), by the identical integrations and the strict bootstrap improvement. The fixed regular strip beyond \(\lambda=a_0\) then has the same \(O_{a_0}(d)\) bound by the regular Gronwall argument. This observation uses the already proved consistency estimate before sharpening it; no parameter differentiability of an SR construction is needed.

**Linear projection.** Fix a real coexact one-form \(X_\ell=*d_q Y_{\ell m}\) for a round scalar harmonic of degree \(\ell\ge2\). Use \(T_\ell=S_q X_\ell\) and \(k_\ell=\ell(\ell+1)-2>0\), so \({\rm div}_q T_\ell=-k_\ell X_\ell\). Projection coefficients below are ordinary scalar components, i.e. the \(L^2\) pairings divided by the squared norms of \(X_\ell,T_\ell\). The chosen mode has nonzero limiting coefficient \(b_\ell\) in \(B^\flat_q/\epsilon\). Such a mode exists by GC-017 (4), since \(B_*\) is coexact and is not Killing. For an axially symmetric marking this can be taken with \(m=0\). In (1) now use \(\operatorname{div}_0 B\) in place of the section b symbol \(d\). The first-order coefficients of \(\widehat Y_0,\eta_0,F_{\rm src}\), divided by \(\epsilon\), are respectively
\[
            y_0=b_\ell/2,\qquad n_0=-k_\ell b_\ell/4,\qquad
            f_\ell=-(k_\ell+2)b_\ell/4\ne0 .
\]
Indeed exact one-forms drop out of the projection on the round sphere. The deviations of the metric, frames and coefficients from their round values in products of deviations cost \(O(d^2)\). The input estimate for the raw family is \(d=O_\gamma(\epsilon)\).

Use \(\tau=-\log r\) and *unscaled* \(v\) as the two independent variables, so \(D=\partial_\tau|_v,\ V=r\partial_v|_\tau\). On \(0\le\tau\le-\log r_*,\ 0<v\le v_{\max}\), take \(1.2r_*<v_{\max}<a_0/2\). Put \(R=1+v/r\) in this paragraph, distinct from the curvature pair above. The projected coefficients of \(H,\widehat Y,\eta\) divided by \(\epsilon\) solve, in the limit, the scalar system
\[
\begin{split}
 \partial_\tau h+(1-1/R)h&=(n-y)/R,\\
 \partial_v y&=(h-y-n)/(r+v),\\
 \partial_v n&=(-3n-k_\ell h)/(r+v),\\
 h(0,v)&=f_\ell\log(v/a_0),\qquad
 y(\tau,0)=y_0,\quad n(\tau,0)=n_0 .                            \tag{4}
\end{split}
\]
For clarity, these are tensor projections on the **parallel screen**. The expansion \(U=I/R+O(d)\), \(C=2/R+O(d v^{-.01})\), \(\mu=-2/R+O(d)\), \(\eta+\bar\eta=2U^*d_\theta\log W\) and GC-010 (5)–(7) give (4) directly. In \(V\eta\), the term \(-X(\eta-\bar\eta)\) contributes \(-2n/R\). The separate \(-p\) contributes \(-(k_\ell h+n)/R\). The metric-gradient part of \(p\) is a gradient at leading order and hence has zero projection. The tensor projection of \(S_q\eta\) equals that of \(\eta\) on \(X_\ell\) by angular integration by parts. Every product omitted at this order, including the drift and screen rotations, is bounded before division by the amplitude, in the required projections, by \(C_{a_0}d^2 v^{-.06}\), using (24) with \(e=d\) and spare angular derivatives. Pure round gradients and their symmetrized derivatives contribute zero. In particular the assertion is an error bound for actual solutions, not a formal differentiation. On \(u=-1\) integrate \(\lambda\partial_\lambda H_*=F_{\rm src}-(\mathscr L-2\kappa)H_*\) from \(a_0\); by (4) of GC-010 the second term is \(O(d^2\lambda^{-.001})\). The coordinate prescription against \(g\), transformed by \(U\) on both indices, has leading map \(I\) since \((R^2 q)(I/R,I/R)=q\). The initial error after division is \(o(1)v^{-.06}\).

For a direct convergence proof, on a fixed \(\tau\) slice solve the last two transport equations by integration from 0. Their linear coefficients are bounded because \(r\ge r_*\). Thus the two differences from the solution of (4) are bounded in supremum by \(C_{a_0}(o(1)+\sup_v v^{.1}|\delta h|)\), using Gronwall and \(\int_0^{v_{\max}}v^{-.1}dv<\infty\). Integrate the first equation in \(\tau\) with the norm \(\sup_v v^{.1}|\delta h|\) and apply Gronwall again on the fixed interval. This proves convergence to (4) uniformly away from \(v=0\). The same argument gives uniqueness and convergence of bounded successive approximations of its time integral equation on short intervals, and then on the finite time range.

**No open shear-free interval in the limiting mode.** For every \(\tau\), \(h(\tau,v)\) is real analytic in \(v>0\) on this interval. To verify this from (4), let \(v\) be complex with \(0<|v|<v_{\max},\ |\arg v|<\pi/3\), use the corresponding logarithm and use the Banach norm \(\sup |v|^{.1}|h|\) on holomorphic functions there. The \(y,n\) equations are integrated radially from zero. The denominators have modulus at least \(r_*\); the integrals converge uniformly on compact subsets, and the iterated integrals converge by the usual factorial estimate for ordered integrals (one integrable \(|v|^{-.1}\) input). Thus they define holomorphic \(y,n\) bounded by \(C_{a_0}(1+\|h\|)\), with linear dependence on \(h\) up to their prescribed constants. The first equation is then a time-dependent affine bounded ODE on that space, with uniformly bounded continuous coefficients. Its Volterra series converges uniformly in the norm. This proves the stated analyticity by restriction to the real interval. Since \(1-1/R=O_{a_0}(v)\) near 0, the same equation gives
\[
                   h(\tau,v)=f_\ell\log(v/a_0)+O_{a_0}(1)
                   \quad(v\downarrow0).
\]
Therefore \(h(-\log r_*,\cdot)\) cannot vanish on (3). Choose one such \(v\) with nonzero coefficient. By the proven convergence the actual shear on that sphere has a nonzero component for all sufficiently small positive amplitudes. It is nonzero somewhere as a tensor.

On the whole interval (3), \(\Lambda=1+v/r_*+o(1)\) uniformly by the clock estimate of GC-017e. For small amplitudes this exceeds \(A_2=2+3c_*\) of (F), as \(c_*<1/100\). The original RSR design cone keeps the entire interval even before the beginning of the gluing overlap \(a_0/2\). Vanishing of shear is a geometric property of the null sheet, invariant under relabeling and positive scaling of the generator. The nonzero component contradicts an exact identification with (F) in this marking. This test distinguishes the two completions without invoking any far nonlinear estimates.


## GC-022e. Local freedom left by the junction

One can see directly why additional information such as (2) is needed. On old \(u=-1\) replace the profile in the shear-versus-metric prescription by
\[
                H_*+\epsilon\psi(v)\,{\rm tf}_{g_0}T_\ell
\]
with \(\psi\) nonzero, smooth, compactly supported in \(r_*/2<v<3r_*/4\), and with any needed finite number of derivatives made small after fixing \(a_0\). For instance require \(|(v\partial_v)^j\psi|\le v^4\) to the required order. The terminal value, the full data near the corner, and all characteristic constraint equations remain compatible when the outgoing equations are integrated with this profile. The new shear is trace-free for the actual metric by the same symmetrization as before. The junction agrees, while (2) for this new profile is false by uniqueness of the linear terminal problem.

To check this as a local spacetime example, retain the original \(H_*\) as *leader*. Only the initial estimates (13) of GC-010 see the extra term. In their proof the initial change in the shear formula and its logarithmic derivatives is \(O(d\lambda^4)\), and the change after ordinary \(V\) differentiation is \(O(d\lambda^3)\), inside the stated margins. The integrations for \(U,C\) and the other initial fields are unchanged at the orders asserted there. The consistency identities, singular subtractions, bootstrap and regular-strip proof all use the same leaders as before. The smooth approximation of GC-018 can agree with this added profile away from the corner since it vanishes identically on a neighborhood of it. Thus one obtains the same uniform bounded-ratio conclusions and affine junction by that argument. In fact on the subdomain \(v<r_*/2\) the old data are identical and the actual solutions agree by GC-001.

The perturbation is detected on the retained design cone already at \(v<r_*\). Subtract the two linear limits in §d on \(0<v<v_{\max}\) with \(3r_*/4<v_{\max}<r_*\). The difference solves (4) with initial \(h=\psi\) and zero boundary \(n,y\). In the real weighted supremum norm the time equation after solving for \(n,y\) is a bounded linear ODE on a finite interval, hence reversible. Its terminal value cannot vanish identically. The projected shears of the two exact constructed solutions thus differ somewhere on the retained sheet for all sufficiently small amplitudes. This last comparison is in the fixed old gauge. It is also visible in the vertex affine data. On a compact interval exhibiting the nonzero difference both old clocks give \(v=r_*(\Lambda-1)+o(1)\) with the same vertex directions. The leading projection remains unchanged by this replacement since the normalized shear has uniformly bounded first derivatives there by GC-010 with \(e=d=O(\epsilon)\), and the screen and affine normalizations on the fixed interval converge to the same flat ones. Thus equality of the marked conformal data would contradict the linear test. This example establishes freedom of the *near* solution while preserving all corner information. It is not a separate assertion of a full global RSR product-coordinate theorem for these perturbed profiles.

