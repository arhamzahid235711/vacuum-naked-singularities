# GC-037. Supplied interiors for the exact second twist

**Claim.** For each supplied realization as below, the same whole-cone MS application holds with its own marked data. Fix that realization, its angular identification, and the complete exterior prescription before varying the repair scale. There is no identification of realizations, of the two seed prescriptions, or of different §8 completions.

**Hypotheses.** Take precisely the homogeneous classical vacuum interior and the two displays of individual estimates in GC-023-condensed, in the original true vertex angles \(\xi\), with \(\mathcal L_J g_0=\mathcal L_J B_0=0,\ J=\partial_\phi\). Replace *only* the two projection hypotheses by the following. With \(F\) from conformal labels \(\omega\) to original labels \(\xi\), assume
\[
 F^*g_0=e^{2\varphi}q,\qquad \operatorname{curl}_q F^*B_0
       =\operatorname{curl}_q Z_*,\qquad Z_*=\epsilon\beta J,\quad
 F^{\pm1}-\mathrm{Id}=O_\gamma(\epsilon).
\]
Use the fixed GC-017 cutoff and multiplier \(\epsilon=d_\gamma\epsilon_{\rm SR}\), an estimate size \(E\lesssim_\gamma\epsilon\), and an angle-only map at the demanded finite orders. Keep the regularity hierarchy of GC-023, including in \(K_*\) the frozen transport orders, angular, conormal and regular data orders of GC-018 and GC-024, and \(2s_*+100,\ s_*=12(n+20)\) usable orders for MS-R5b, allowing finite reserves for differentiations and changes of labels. Choose \(N_2=\lfloor3N_1/4\rfloor\ge4(K_*+20)\), the small weight losses and \(\gamma\) for those orders before the amplitude.

These are geometric hypotheses on a single solution. In SR lines 5977–85, 5992–99, \(F=\mathcal F_X\), \(\|X\|_{H^{N_1}}\lesssim\epsilon_{\rm SR}\) gives the map bounds through \(C^{N_1-2}\) by Sobolev and the differentiated flow and inverse flow equations. The two tensor identities by themselves are not the small-map estimate. SR 2972–74, or 6101–02, gives the size of \(E=\epsilon_{\rm SR}\|(T_{\rm low},T_{\rm high})\|_{H^{N_1-3}}\) for a supplied normalized pair. Conversely \(\epsilon\lesssim_\gamma E\) follows already from the nonzero prescribed curl and the \(O(E)\) raw shift trace. For an actual axial pair, SR 3312–16 gives trace symmetry by letting \(\hat\epsilon\downarrow0\) on the same solution. SR 6178–83 asserts the corresponding seed estimate for its selected output, giving axial seeds for exact \(Z_*\) if uniform for that output. One can require trace symmetry directly. Neither a value of the raw rotational mode nor a half-turn symmetry is needed. No existence theorem or top-order seed bound is inferred from the individual estimates.

**Proof of the replacement.** Keep the lapse splitting and the vertex estimates in the original angles. GC-023 and GC-031 before the curl step give GC-015, the conormal bounds, \(g_0-q,B_0,\eta_0,C_0-2=O_\gamma(\epsilon)\), \(2P_0=\kappa\), and GC-017 (3),(7). Integrate (3) with \(D=\operatorname{div}_{g_0}B_0\):
\[
 4\kappa\,\mathrm{Area}_{g_0}
 =\int (|S_{g_0}B_0|^2/4-D^2/2)\,dA_{g_0}.
\]
Hence \(\kappa=O_\gamma(\epsilon^2)\), then \(D=O_\gamma(\epsilon^2)\) by (3) using one spare angular derivative. Put \(\bar B=F^*B_0\). The pullback has \(\varphi,\bar B=O_\gamma(\epsilon)\), so round Hodge inversion gives
\[
 \bar B=Z_*+\nabla_q f,\qquad \int f\,dA_q=0,\qquad
 \Delta_q f=F^*D-2\bar B\varphi=O_\gamma(\epsilon^2).
\]
Thus \(\nabla_q f=O_\gamma(\epsilon^2)\). Pushing back by \(F^{-1}\), with the derivative reserve for the fixed smooth \(\beta J\), proves **GC-017 (4) in the original angles with \(c_\epsilon=0\)**. This is only the leading coefficient. It does not prescribe the exact original curl.

Now GC-017 (5)–(14) hold in the original angles, including \(\kappa=\epsilon^2 A/16+O_\gamma(\epsilon^3)>0\), the meridional drift (6) with moving middle zero allowed, nonflatness, and the damped forward transport. These transfer by angular conjugacy. The proof requires no preliminary equivariance of \(F\). In fact \(F^*J\) is round conformal Killing and commutes with \(\bar B\), so the bracket test GC-017f (26), using only the just-proved quadratic gradient bound, makes it a multiple of \(J\). Its minimal period and closeness to \(J\) make the multiple \(+1\). Thus \(\varphi,f\) are axial. Do not apply a subsequent Möbius boost, which could change the specified twist.

**Matching and full prescription.** Use GC-028b,c on this solution's own trace. The upper shift on the front is \(B_0/r\), \(r=-u\). The exterior power lapse there is \(r^\kappa\). On \(u=-1\) prescribe \(v^\kappa\Omega=1\) and
\[
 (\lambda\partial_\lambda+\mathscr L-2\kappa)H_*=
 \nabla\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0-C_0 S B_0/4,\qquad
 H_*(a_0)=0,\qquad X^\circ_{AB}=(H_*)_{C(A}g_0^{CD}\gamma_{B)D}.
\]
All these operations use the actual metric and commute with \(F\). The displayed forcing, including the minus sign on \(2\kappa\) at left and the quarter on the right, and the half on \(\operatorname{div}S B_0\) in the torsion equation come from GC-028 (2). The constant-bracket ansatz and terminal zero are choices. Given those choices the forcing is forced by the matching, and the common stationary shear follows from GC-017 (14)–(17). GC-018 and GC-010 give the wedge. The consistency cancellation at the end of GC-027h uses only the geometric equations and \(O_\gamma(\epsilon)\) bounds. GC-017d therefore gives the common affine first jet with the actual interior lapse integral on its side, without assuming an interior lapse limit. GC-030's nonidentity test also persists because all uses of \(g_0-q\) in the first-order projected coefficients multiply an \(O_\gamma(\epsilon)\) variation or a round gradient with zero projection, so linear metric smallness suffices.

Use GC-028d,e with \(\Theta=F^{-1}\) and the **supplied** interior optical parameter. Keep \(u=-r_*=-a_0^2\) through all of \(v\le a_0\), including the overlap \([a_0/2,a_0]\). The auxiliary spatial region through \(48r_*<a_0/2\) is covered. The original centre normalization gives \(K=-2\nabla u\). Thus \(s_H=\int_{-r_*}^0\Omega^2(-r_*,v,\Theta(\xi))\,dv\) in conformal labels. Use \((\partial_u+b)P=0,\ P(-v,v,\omega)=\omega\), \(\Psi_v(\xi)=P(-r_*,v,\Theta(\xi))\) on the overlap, then \(\partial_v\Psi_v=b^o\circ\Psi_v\), \(s_v=(\Omega^o)^2\circ\Psi_v\), \(\Lambda=s/r_*\). The near-identity maps and regular compact bounds give the required mixed \(O_{\gamma,a_0}(\epsilon)\) deviations. Apply the fixed GC-024d free continuation rule to **this** overlap in these labels, with its old \(v\) clock and tail \(Q=r_*/\alpha\). The cutoff and round elliptic choice need not commute with arbitrary relabeling. Equality of all marked data and any product comparison have precisely the same earlier-piece, free-input, regularity and domain qualifications as GC-028d,e and MS-R4–5.

**Scope.** This argument needs no source existence proof and no uniqueness of the inverse or of the rough germ. The second direct construction gives the geometric nonempty case. Membership in SR's technical definition additionally requires the specified source solution and autonomous flow. No use is made of the literal upper limit \(0\) at SR 6188, which would give a rigid rotation instead of the chosen RSR 1519 twist. For the separate literal RSR regular-tuple label (1550–56), the remaining issue is the stronger \(H^{N_0}\) bound on \(\varphi\). Require it separately if that label is asserted for a supplied solution. The two pullback identities and linear estimates used here give only \(O_\gamma(\epsilon)\) directly. Even a quadratic curvature bound in a conformal chart leaves the linearized \(\ell=1\) kernel. The direct construction controls this by its own normalization. It is unnecessary for the MS conclusion.
