# GC-010. Dyadic spatial and conormal estimates for the RSR exterior

Status. A direct a priori argument for geometric RSR data, at any prescribed finite order. It uses the local characteristic regularity near the initial axes. Two discrepancies in the arXiv exterior data formulas are resolved by stating the geometric equations explicitly. No claim of novelty or of global stability.

## GC-010a. Scope and data

Use the original exterior angular gauge
\[
 g_{(4)}=-2\Omega^2(du\,dv+dv\,du)+\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),
 \qquad r=-u,\quad \lambda=v/r,\quad \tau=-\log r,
\]
with tensor products understood. Denote the small fixed terminal parameter \(\underline v\) of the outgoing profile by \(a_0\). Assume \(-1\le u<0,\ 0<v\le a_0\). The region of interest has \(\lambda\le 1\), or any fixed finite upper bound in the chart. Use an angular round metric \(q\) independent of \(u,v\).

Fix any positive integer \(n\). Choose sufficiently high regularity parameters in RSR and SR, e.g. \(10(n+100)\) usable angular derivatives for the rough local existence statement and the profile bounds. Increasing \(N_0,N_1\) by the large factors used in the papers may be necessary. This does not upgrade a fixed finite-regularity spacetime to all orders. Choose \(a_0\) sufficiently small, then the small-data parameter sufficiently small depending on these choices. Constants may depend on \(n,a_0\).

For \(t=u+v,\ s=v-u,\ x=s\theta\), identify the angles with those of \(q\). Write \(h,k\) for the first and second fundamental forms on \(t=0\). Under the data specified below one has, for some \(c>0\),
\[
 \sum_{j=0}^n s^j|\partial_x^j(h_{ab}-\delta_{ab})|
 +\sum_{j=0}^n s^{1+j}|\partial_x^j k_{ab}|
 \le C_n\epsilon^c,\qquad 0<s\le 2a_0.
 \tag{1}
\]
Components are Cartesian. At the outer boundary this is one-sided unless the chart extends. In RSR §8 one needs this only through \(s=2a_0^2\), safely inside. Multiplicative rescaling changes nothing. The proof bounds spacetime derivatives in a fixed relative neighborhood of \(t=0\), with radial derivatives included.

### Source data and a convention check

Sources checked directly are Rodnianski and Shlapentokh-Rothman, arXiv:1912.08478v2 (RSR), especially §§2, 4–8, and Shlapentokh-Rothman, arXiv:2204.09891 (SR), especially the self-similar identities and the gluing calculation near the end. Source references use the line numbers in the two arXiv TeX archives. The regularity input for this a priori argument is bounded high angular regularity near the initial axes on compact \(u<0\) sets plus the classical vacuum equations for \(v>0\). For the raw family this input is established independently by GC-018 §§a–c for exact limits on lower sublevels. RSR Proposition 5.4 is an older source of the intended local class. The boundary quantities must solve the vacuum constraints with their prescribed homogeneity. This qualification matters.

Write \(g=r^{-2}\gamma,\ B=rb,\ W=\lambda^\kappa\Omega\). Their values at \(\lambda=0\) are \(g_0,B_0,W_0\) independent of \(\tau\), with \(g_0-q,B_0,W_0-1\) small to the stated high order and \(0<\kappa\lesssim\epsilon^2\). Denote all small seed bounds by \(d\ll1\). For (1) stated in terms of \(\epsilon\), take \(d\le C\epsilon^{c_0}\). For the preliminary input ball of GC-027a instead use \(d=C(\delta_0+\epsilon)\) as in GC-016 and read the right hand side of (1) as \(C_{n,a_0}d^{1/4}\). The proof up to that conversion uses only the smallness of \(d\), with \(0<\kappa\lesssim\epsilon^2\) and \(\epsilon\lesssim d\). The case of SR has \(W_0=1\) in the normalized exterior gauge. Let \(X=r\Omega^{-1}\chi,\ Y=r\Omega\underline\chi\) in a physical orthonormal angular frame, and put \(C=\operatorname{tr}X,\ H=\widehat X,\ \mu=\operatorname{tr}Y,\ P=r\Omega\underline\omega\). The torsions \(\eta,\bar\eta,\zeta\) are multiplied by \(r\) in that frame, equivalently treated as the original coordinate one-forms on the normalized spheres. Here \(\bar\eta\) is the incoming torsion. Then \(\eta+\bar\eta=2d_\theta\log W,\ 2\zeta=\eta-\bar\eta\). At the incoming boundary, using normalized angular bilinear forms,
\[
 Y_0=-g_0+\tfrac12 {\cal L}_{B_0}g_0,\quad
 \mu_0=-2+\operatorname{div}_0B_0,\quad 2P_0=\kappa-B_0\log W_0.
\]
The incoming Raychaudhuri equation holds by the regular tuple constraint. The regular vacuum corner choices for \(\eta_0,C_0\) obey
\[
\begin{split}
 (2-\operatorname{div}_0 B_0)\eta_0-{\cal L}_{B_0}\eta_0
 &=-2d_\theta(B_0\log W_0)+\operatorname{div}_0\widehat Y_0-\tfrac12 d_\theta\mu_0,\\
 B_0 C_0+(1+\mu_0-4P_0)C_0
 &=-2K_0+2\operatorname{div}_0\eta_0+2|\eta_0|^2.
\end{split}\tag{2}
\]
Thus \(\eta_0,C_0-2\) are small. For the first equation use the coordinate Lie form of the incoming torsion equation and substitute incoming Codazzi. This gives
\[
 (r\partial_u+{\cal L}_B)\bar\eta=\mu\eta+\operatorname{div}\widehat Y-\tfrac12d_\theta\mu,
\]
where the derivative is at fixed \(v\). The second follows by substituting Gauss in the incoming transport of \(C\). Transport uniqueness then propagates the same homogeneous values along \(\lambda=0\).

The outgoing initial hypersurface \(u=-1\) has \(W=W_0\) constant in \(v\). Use the RSR prescription for the coordinate shear in Proposition 5.4, item (4), with trace-free \(g_0\) profile \(H_*(\lambda)\) from the frozen shear equation
\[
 \lambda\partial_\lambda H_*+{\mathscr L}_{B_0}H_*-4P_0 H_*
 =\nabla_0\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0-\tfrac12 C_0\widehat Y_0,
 \qquad H_*(a_0)=0.                                  \tag{3}
\]
The RSR frozen operator is
\({\mathscr L}_{B_0}M={\cal L}_{B_0}M-(\nabla_0\widehat\otimes B_0)^C{}_{(A}M_{B)C}-\tfrac12(\operatorname{div}_0 B_0)M\).
In particular \(\widehat Y_0=\tfrac12\nabla_0\widehat\otimes B_0\) with RSR's unhalved definition of \(\nabla\widehat\otimes\). In their arXiv v2 source the displays in Lemmas 5.1 and 5.3 (lines 2324 and 2368) give twice the terms involving respectively \(\operatorname{div}_0\widehat Y_0\) and \(C_0\widehat Y_0\). Compare their lines 917 and 1015 and SR source lines 464, 2567, 2580, 6066, 6409. The literal doubled terms are incompatible with a nontrivial homogeneous vacuum boundary and the stated conventions. Equations (2)–(3) encode the geometric prescription. Use the sign of the shift in the boundary statement in RSR Proposition 5.4, also when reading its proof. The exterior and interior determine the limiting shear by the same frozen stationary equation for compatible data.

We use that \(H_*\) has a finite angular limit as \(\lambda\downarrow0\) for each fixed seed and, for any fixed finite number of conormal derivatives and sufficiently many angular derivatives,
\[
 \|(\lambda\partial_\lambda)^j H_*(\lambda)\|_{H^m(q)}
 \le C_m d\,\lambda^{-1/1000}.                        \tag{4}
\]
The second fact follows directly from (3). In \(z=\log(a_0/\lambda)\), angular transport has order-\(m\) growth coefficient \(O_m(d)\) and forcing \(O_m(d)\), giving \(C_m dz\exp(C_m dz)\) at \(j=0\). Reapply (3), paying one angular derivative per \(j\). For the limit in the raw family use GC-017 (14)–(15) directly. For a reference satisfying all the original frozen theorem hypotheses, RSR §4, Proposition 4.18 applies as in Lemma 5.3. The two numerical corrections leave its transport smallness and near-axisymmetry hypotheses intact. For (2) the operators are constant nonzero multiples of the identity plus small-coefficient transport. Integrate in the bounded direction along the flow, where commuted angular derivatives cost \(\exp(C_m d|z|)\) and the homogeneous factor decays at a fixed rate. Commuting the azimuthal derivative gives the corresponding high-power estimate, as every new term includes an azimuthal derivative of a coefficient. Thus the right side of (3) satisfies the same bounds as the input in RSR Lemma 5.3. We do not infer a uniform \(O(d)\) bound at \(\lambda=0\).

No entire-region high-order estimate from RSR §6 is used below. If an exterior is specified only by abstract boundary homogeneity, the outgoing profile hypothesis is additional and must be checked.


## GC-010b. A closed angular system without losing frame derivatives

Use
\[
 D=r\partial_u|_v=\partial_\tau+\lambda\partial_\lambda,\quad
 V=r\partial_v|_u=\partial_\lambda,\quad T=\lambda V,\quad
 D_B=D+B^A\partial_A,\qquad [V,D]=V.
\]
Choose an isometry \(U:(T\mathbb S^2,q)\to(T\mathbb S^2,g)\) with \(U_0\) the positive isometry at \(\lambda=0\). Require \(E=r^{-1}U\) to be parallel for the projected, or screen, connection along \(V\). Pull all physical orthonormal components back by \(E\) to the fixed bundle. In this notation \(X,Y\) are symmetric endomorphisms for \(q\), as needed also as \((0,2)\) tensors. The normalized angular derivative \(\nabla\) is the derivative in \(g\) pulled back by \(U\), including its direction slot. In direction \(Z\) on the coordinate sphere the pulled back derivative is \(\nabla^q_Z+\mathfrak a(Z)\) for a skew endomorphism \(\mathfrak a(Z)\). For evolution along \(D_B\) the pulled back projected derivative is
\[
 \mathcal D=D+\nabla^q_B+\mathfrak c
\]
where \(\mathfrak c\) acts on the indicated tensor representation. This formulation is global without a global orthonormal frame on the sphere. The normalized vacuum curvature components in this frame are
\[
 A=r^2\Omega^{-2}\alpha,\quad p=r^2\Omega^{-1}\beta,\quad R=(R_1,R_2)=r^2(\rho,\sigma),
 \quad Q=r^2\Omega\underline\beta,\quad F=r^2\Omega^2\underline\alpha.
\]
Here \(Q\) is a one-form. The lower-case \(q\) remains the round metric.

The following equations follow by multiplication of the RSR null equations by the indicated weights:
\[
\begin{array}{ll}
 VU=-\Omega^2 UX, & VB=-4\Omega^2 U\zeta^\sharp,\\
 D_B\log W=\kappa-2P, &
 VP=\Omega^2(R_1/2+|\eta|^2/2-\eta\cdot\bar\eta),\\
 VX=-\Omega^2(X^2+A), &
 V\eta=\Omega^2(-X(\eta-\bar\eta)-p),\\
 \mathcal D Y=-Y-Y^2-4PY-F, &
 \mathcal D\bar\eta=-\bar\eta-Y(\bar\eta-\eta)+Q .
\end{array}                                                       \tag{5}
\]
Additional equations, used below for consistency and derivative estimates, are
\[
\begin{split}
 \mathcal D H+(1+\mu/2-4P)H&=\nabla\widehat\otimes\eta+\eta\widehat\otimes\eta-C\widehat Y/2,\\
 D_B C+(1+\mu/2-4P)C&=2R_1+2\operatorname{div}\eta+2|\eta|^2-H\cdot\widehat Y,\\
 V\widehat Y&=\Omega^2\big(-C\widehat Y/2+\nabla\widehat\otimes\bar\eta+
   \bar\eta\widehat\otimes\bar\eta-\mu H/2\big),\\
 V\mu&=\Omega^2\big(-C\mu/2+2R_1+2\operatorname{div}\bar\eta
                    +2|\bar\eta|^2-H\cdot\widehat Y\big).
\end{split}                                                       \tag{6}
\]
In particular the first equation with coefficients frozen on \(\lambda=0\) in this frame is (3). The shifted torsion identity is \(2\nabla\log W=\eta+\bar\eta\). Codazzi, Gauss and curl read
\[
\begin{split}
 p&=-\operatorname{div}H+\tfrac12(d C+C\eta)-H\cdot\eta,\\
 Q&=\operatorname{div}\widehat Y-\tfrac12 d\mu+\tfrac12\mu\eta-\widehat Y\cdot\eta,\\
 R&=(-K_g-C\mu/4+\widehat Y\cdot H/2,\ \operatorname{curl}\eta-\widehat Y\wedge H/2).
\end{split}                                                        \tag{7}
\]
The \(d C,d\mu\) on the right mean normalized angular differentials.

A valuable point is the absence of angular derivatives in the \(V\) equations for \(\mathfrak a,\mathfrak c\), even at top order. Let \(R^\Pi\) be the curvature of the screen connection, with convention \([\nabla_X^\Pi,\nabla_Y^\Pi]-\nabla_{[X,Y]}^\Pi\). For angular \(Z\) independent of \(\lambda\),
\[
 V\mathfrak a(Z)=E^{-1}R^\Pi(V,Z)E,\qquad
 V\mathfrak c=E^{-1}R^\Pi(V,D_B)E+\mathfrak a(VB).
                                                               \tag{8}
\]
Indeed the extra term in the second identity follows from \([V,D_B]=V+VB\), after subtracting the derivative of \(\nabla^q_B\). To check the orders, for screen vectors \(e,f\) let \(N_X e=(1-\Pi)\nabla_X e\). The screen curvature is the projected ambient curvature plus the antisymmetrized product of \(N_X,N_Y\), by differentiating the orthogonal splitting. In a normalized null frame \(N_V e\) has only its \(e_4\) component, of size \(\Omega\bar\eta(e)\), and \(N_{D_B}e\) has only its \(e_3\) component, of size \(\Omega\eta(e)\). For \(Z\) angular the \(e_3\) component is \(\Omega X(U^{-1}Z,e)/2\). The ambient components with three angular slots and one \(e_4\) are linear in \(\beta\) by the vacuum traces in screen dimension two. Those with \(e_4,e_3\) and two angular slots in the two antisymmetric pairs are linear in \(\sigma\). Thus the first right side is \(\Omega^2\) times a fixed contraction of \(p,X\bar\eta,U^{-1}Z\), linear separately in the last argument and the pair \((p,X\bar\eta)\). The second is \(\Omega^2\) times a smooth algebraic function of \(R_2,\eta,\bar\eta,\mathfrak a,U\), linear in \(R_2\). This also defines its exact value without a convention choice for the sign of the ambient curvature. At the incoming boundary \(\mathfrak a_0,\mathfrak c_0=O(d)\) are determined from \(g_0,U_0,B_0,Y_0\). For instance the projected torsion-free identity gives
\[
 (D+\nabla^q_B)U=U\mathfrak c+\nabla^q_{U(\cdot)}B-U-UY.
                                                               \tag{9}
\]
It follows by writing \(\Pi\nabla_{D_B}E(e)=\Pi[D_B,E(e)]+\Pi\nabla_{E(e)}D_B\). Equation (8) is what permits commuting *fixed* angular derivatives at top order.

For reference here is the detailed structure of the Bianchi equations used in the estimates. Suppress fixed contractions and stars only in terms marked \({\cal O}(\cdot)\), which are linear combinations of the monomials shown with fixed numerical coefficients. With \(J\) the angular Hodge operator, the pairs have principal angular operators
\[
\begin{array}{c|l|l}
 i & \mathcal D f_i\text{ principal} & Vf_{i+1}/\Omega^2\text{ principal}\\ \hline
 0&\nabla\widehat\otimes p&\operatorname{div}A\\
 1&\nabla R_1+J\nabla R_2&(\operatorname{div}p,-\operatorname{div}Jp)\\
 2&(-\operatorname{div}Q,-\operatorname{div}JQ)&-\nabla R_1+J\nabla R_2\\
 3&-\operatorname{div}F&-\nabla\widehat\otimes Q
\end{array}\qquad (f_0,\ldots,f_4)=(A,p,R,Q,F).
\]
The sign convention for \(J\) is the one in the Bianchi equations, with the two principal operators of each row negative adjoints after weighting an extreme symmetric trace-free component by \(1/2\). The zeroth-order terms in these columns are
\[
\begin{array}{c|l}
i &\mathcal D f_i\text{ lower}\\ \hline
0&-(2+\mu/2-8P)A+{\cal O}(HR,(\eta,\bar\eta)p)\\
1&-(2+\mu-4P)p+{\cal O}(HQ,(\eta,\bar\eta)R)\\
2&-(2+3\mu/2)R+{\cal O}(HF,(\eta,\bar\eta)Q)\\
3&-(2+2\mu+4P)Q+\eta\cdot F
\end{array}
\quad
\begin{array}{c|l}
i &V f_{i+1}/\Omega^2\text{ lower}\\ \hline
0&-2Cp+(2\nabla\log W+\eta)\cdot A\\
1&-3CR/2+(-\widehat Y\cdot A,\widehat Y\wedge A)/2+
            {\cal O}((\eta,\bar\eta)p)\\
2&-CQ+{\cal O}(\widehat Y p,(\eta,\bar\eta)R)\\
3&-CF/2+{\cal O}(\widehat Y R,(\eta,\bar\eta)Q).
\end{array}                                                     \tag{10}
\]
For instance \(\Omega^{-1}\) on \(p\) contributes \(2P\) to its incoming coefficient, and \(\Omega^{-2}\) contributes \(4P\) to that of \(A\). The angular differentiation of \(\Omega^2 A\) in the \(p\) equation accounts for \(2\nabla\log W\). In the standard \(e_4\underline\beta\) equation the trace term multiplies \(\underline\beta\), as also used in RSR's subsequent calculations. With the chosen powers the nonaffinity \(\omega\) drops out of all these equations. If needed it is recovered from \(T\log\Omega\).


## GC-010c. Leaders, finite-strip justification and consistency identities

Work first in \(0<\lambda\le a_0\). Fix a large angular index \(M\ge 8\) leaving a reserve of angular derivatives for the estimates of initial data and the finite-strip justification. All norms in this section are the fixed \(H^M(q)\), or at a few extra derivatives where indicated. Constants in the following bounds are independent of \(a_0\le1\) and of \(d\), unless marked otherwise. A smaller upper bound on \(\kappa\) than \(10^{-5}\) is harmless.

Write \(\mathcal D_0=D+\nabla^q_{B_0}+\mathfrak c_0\). Along the boundary, in normalized frames, put
\[
 X_*=C_0 I/2+H_*,\quad A_*=-W_0^{-2}\lambda^{2\kappa}V H_*,
\]
and define \(p_*,Q_0,R_*\) by (7), replacing \(X\) by \(X_*\) and all other geometric inputs by their subscript-zero values. Set
\[
 F_0=-\mathcal D_0Y_0-Y_0-Y_0^2-4P_0Y_0 .
\]
This is trace-free by the boundary Raychaudhuri equation. It is the incoming boundary value of \(F\) by the incoming shear equation. One may pass to the boundary in weak \(\tau\)-derivatives at fixed \(v\) to identify it. The analogous argument for \(P,Y,\eta,C\) gives exactly (2) and the geometric values above. As \(H_*\) tends to its limit, the limit solves the stationary form of (3), since the logarithmic derivative has a limit by (3) and hence that derivative tends to zero. The actual \(H\) tends to the same limit along the boundary by the first equation in (6) and uniqueness from the corner. All these stationary identities are at fixed angle in the indicated frames.

The following principal cancellations are exact:
\[
\begin{split}
 \mathcal D_0 A_*+(2+\mu_0/2-8P_0)A_*&=0,\\
 Vp_*&=\Omega_*^2\big(\operatorname{div}_0 A_*+
                  (2\nabla_0\log W_0+\eta_0)\cdot A_*\big),\\
 VR_*&=\Omega_*^2(-\widehat Y_0\cdot A_*,\widehat Y_0\wedge A_*)/2,
 \qquad\Omega_*^2=\lambda^{-2\kappa}W_0^2 .
\end{split}                                                       \tag{11}
\]
Indeed the frozen shear equation in the parallel frame is
\(\mathcal D_0 H_*+(1+\mu_0/2-4P_0)H_*=\text{source in (3)}\).
Differentiate in \(\lambda\), using \([V,\mathcal D_0]=V\) and \(D_{B_0}\log(\lambda^{2\kappa}W_0^{-2})=4P_0\). The other two follow from the angular formulas defining the leaders.

For each \(Z\) in
\[
 \{B,P,\mathfrak c,Y,F\}
\]
define \(Z_1(\lambda)\) by integrating from \(0\) to \(\lambda\) its exact \(V\) right side in (5), (8), (6), (10), respectively, with \(\Omega_*, X_*,p_*,R_*\) in place of the corresponding variables and subscript-zero values for all other variables. In particular in \(VF\) use \(Q_0,F_0\). These are explicit fixed functions independent of \(\tau\). For the order estimates below, (4) gives
\[
 |H_*|+|\lambda A_*|+|p_*|+|R_*|\lesssim d\lambda^{-.001},
 \quad |Q_0|+|F_0|\lesssim d,\quad
 |Y_1|\lesssim\lambda^{.99},\quad
 |B_1|+|P_1|+|\mathfrak c_1|+|F_1|\lesssim d\lambda^{.99}.
                                                               \tag{12}
\]
Here and until the end of the angular argument vertical bars denote the stated Sobolev norm. These estimates hold at the extra orders needed for differentiating leaders and with any fixed number of \(T\) derivatives. The central gain will be to subtract \(F_1\) before estimating the incoming Sachs equation for \(Y-Y_0-Y_1\). There is then room for an energy giving a decay exponent *strictly greater than one* on the \(D\)-characteristics.

### Initial bounds

Let
\[
 (f_0',f_1',f_2',f_3',f_4')=(A-A_*,p-p_*,R-R_*,Q-Q_0,F-F_0-F_1).
\]
At \(u=-1\) one has
\[
\begin{split}
 |f'_0|&\lesssim d\lambda^{-.04},\\
 |f'_1|+|f'_2|+|f'_3|&\lesssim d\lambda^{.94},
 \qquad |f'_4|\lesssim d\lambda^{1.9},\\
 |Z-Z_0-Z_1|&\lesssim\lambda^{1.9}\qquad (Z=B,P,\mathfrak c,Y,F).
\end{split}                                                        \tag{13}
\]
Also \(|X-X_*|\lesssim\lambda^{.97}\) and the differences of \(U,\mathfrak a,B,Y,P,\mathfrak c,\eta,\bar\eta\) from their subscript-zero values are \(O(\lambda^{.97})\). All these estimates hold at a fixed number of extra angular orders. Here are details to see the uniform constants, especially that no factor like \(\epsilon^{-N_1}\) enters.

* In coordinates the RSR outgoing shear is \((H_*)_{C(A}(g_0^{-1})^{CD}g_{B)D}\) on \(r=1\). After the frame change it is a smooth linear function of \(H_*\) with coefficients depending on \(U,U_0\), equal to the given \(H_*\) at \(U=U_0\). Use \(VU\) and \(VC=-\Omega_*^2(C^2/2+|H|^2)\) first. On a bounded neighborhood of the corner coefficients their right sides cost at most \(C\lambda^{-.004}\) in the stated high norms. Integrating closes this neighborhood for small \(a_0\). In particular \(U-U_0,C-C_0=O(\lambda^{.99})\) and \(H-H_*=O(d\lambda^{.98})\). Apply \(T\) to the smooth linear expression for \(H-H_*\) to get the same bound, using \(TU=O(\lambda^{.99})\). Substitution in \(A=-\Omega^{-2}VH-CH\) gives the bound on \(f'_0\). Higher \(T\) derivatives follow by differentiating the \(U,C\) equations in succession. The same \(T^j(H-H_*)\) bound holds for each such order by (4).
* The angular frame connection comes directly from \(g,U\) at one extra derivative. In \(V\eta\) use \(p\) from (7) and \(\bar\eta=2\nabla\log W_0-\eta\). This is an ordinary equation with integrable coefficients and angular derivatives only of known functions. It yields \(\eta-\eta_0=O(d\lambda^{.97})\) and the estimate on \(f'_1\). Use (7) for \(R\) in (6) to find \(Y\), again without derivatives of unknown functions. Then obtain \(Q\) by (7), \(B,P,\mathfrak c\) by (5), (8), and \(F\) by (10). These operations use finitely many extra derivatives. Each integrand after removing its leading value costs \(O(\lambda^{.93})\) or better because each remaining term contains a difference already estimated. In the \(F\) equation integrate the bounded linear coefficient of \(F-F_0\) first, then subtract \(F_1\).
* For the small factor \(d\) in the curvature bounds, compare the preceding initial equations to the flat initial profile \(U=(1+\lambda)^{-1}I,\ X=(1+\lambda)^{-1}I,\ Y=-(1+\lambda)^{-1}I,\ \Omega=1\) with all torsions, \(B,P,\mathfrak a,\mathfrak c\) and curvatures zero. Differences of the increments of \(U,C,Y\) from their flat increments are \(O(d\lambda^{.97})\) by the same integrals. Indeed \(|\lambda^{-2\kappa}-1|\lesssim d\lambda^{-.001}\), the high-angular coefficients have bounded derivatives on the neighborhoods just used, and all nonconstant profiles are \(O(d\lambda^{-.001})\). Each curvature remainder in (7) vanishes for flat data. Subtracting the flat increments in each difference of products, or using the fundamental theorem of calculus on those products, gives (13) at the indicated slightly weaker exponents. The \(F\) equation has only terms vanishing when curvature vanishes. This gives its extra \(d\) as well.

### Two consistency estimates in the incoming equations

The leading fields in (11) were defined by angular identities and outgoing equations. To justify their use in *incoming* transport, the following procedure avoids assuming any formal expansion of the solution. Denote the right sides for \(D R,D Q,D Y\) in (5), (10), moving \(B,\mathfrak c\) terms to the right, by \({\cal G}_R,{\cal G}_Q,{\cal G}_Y\). Write \(*\) for substitution of the leaders \(X_*,p_*,R_*\) and all other subscript-zero values. Then
\[
 |D R_*-{\cal G}_R(*)|\lesssim d^{1/4}\lambda^{.60},
 \qquad D Q_0-{\cal G}_Q(*)=0.                               \tag{14}
\]
Furthermore, denoting by \(+\) the substitution of \(Z_0+Z_1\) for \(Z=B,P,\mathfrak c,Y,F\),
\[
 |D(Y_0+Y_1)-{\cal G}_Y(+)|\lesssim\lambda^{1.85}.
                                                               \tag{15}
\]
The expressions on the left depend on \(\lambda,\theta\) alone because \(D\) on any leader is \(T\). Hence it suffices to evaluate them at \(\tau=0\) for all \(\lambda\).

At that initial hypersurface (5), (6), (9), (13) give
\[
 |D W|+|D U|+|D Y|+|D\bar\eta|+|D(X-X_*)|\lesssim\lambda^{.92}.
\]
Indeed the order-zero terms cancel by the stationary incoming equations and (3). For \(C\) this uses the cancellation \(2R_{*,1}-H_*\cdot\widehat Y_0=-2K_0-C_0\mu_0/2\). The same bounds with an arbitrarily small loss, say exponent \(.90\), hold for \(D\mathfrak a,Dg,D K_g,D\eta\) by the angular definitions, \(\eta=2\nabla\log W-\bar\eta\) and extra regularity on the initial hypersurface. Differentiate (7) there to get \(|D(R-R_*)|+|D(Q-Q_0)|\lesssim\lambda^{.87}\). Replacing the true coefficients in \({\cal G}_{R,Q}\) by the leaders makes an error \(O(\lambda^{.87})\) for the same reason. The \(Q\) defect is independent of \(\lambda\), hence zero. The \(R\) defect is also bounded by \(C d\lambda^{-.01}\) directly from (12). Interpolating proves (14).

For (15), \(VY_1\) is exactly the frozen right side of the \(VY\) equation. Use \([V,D]=V\) and differentiate that expression and the full one by \(D\). All differences in the preceding paragraph, including \(D(R-R_*)\), cost \(O(\lambda^{.87})\). Differentiation of \(\lambda^{-2\kappa}\) only multiplies it by a constant. Thus
\[
 |V D(Y-Y_0-Y_1)|=|(D+1)V(Y-Y_0-Y_1)|\lesssim\lambda^{.85}
\]
on the initial hypersurface. The \(D\) difference vanishes in the limit there. Integrate in \(\lambda\) and then substitute the actual \(DY\) equation and (13). This proves (15). No derivative transverse to the initial hypersurface was guessed from initial values. All \(D\)-derivatives in this argument came from equations valid on the \(v>0\) side.

### Finiteness for cutoff arguments

Here constants may depend on any compact bound \(\tau\le L\), the fixed seed and its rough local bounds. One needs a small strip at \(v=0\) on such compact sets to have finite weighted norms before the uniform estimates. By the local bounds, (7) with extra angular derivatives and (5)–(8), \(X,Y,\eta,\bar\eta,U,W,B,\mathfrak a,\mathfrak c,P,p,R,Q,F\) are bounded in the needed angular norms there. In more detail, the angular metric is controlled by its transport from the boundary and the high bounds on \(X\), the two curvature identities and Codazzi bound \(p,R,Q\), and the \(VF\) equation with finite boundary limit bounds \(F\). If starting just with the local fluxes in RSR Proposition 5.4, the rough angular torsion is also bounded. Substitute (7) in the coordinate \(V\eta\) equation, eliminate \(\bar\eta\) by \(W\), and integrate the resulting linear equation from its trace, or from a regular positive \(\lambda\) cut. The coefficient is \(O_L(\lambda^{-2\kappa})\). The unscaled choice of \(\epsilon\)-dependent constant is allowed here.

The outgoing equations for \(Y,U,\mathfrak a,P,\eta,B,\mathfrak c,F,Q\) then yield \(O_L(\lambda^{1-2\kappa})\) increments from the boundary. For \(W\), integrate the \(D_B\) equation along fixed \(v\) over the bounded time interval with these increments. Recover \(\bar\eta\) by angular differentiation. The \(A-A_*\) equation using (11) now has bounded transport coefficients and forcing \(O_L(\lambda^{-.03})\) with enough angular derivatives to spare, because all coefficients multiplying \(A_*\) have the indicated increments. Integrating along fixed \(v\) gives \(f'_0=O_L(\lambda^{-.04})\). Integrating \(VX\) after subtracting \(VH_*\), with the incoming traces matched, gives \(X-X_*=O_L(\lambda^{.94})\). Apply (7) and then \(VF\) to get \(f'_1,f'_2,f'_3=O_L(\lambda^{.90})\), \(f'_4=O_L(\lambda^{1.86})\). The same method gives \(Y-Y_0-Y_1=O_L(\lambda^{1.86})\). These exponents suffice for the weighted cutoff limits and the continuity argument below. All finite-strip derivations allow losing several angular derivatives from the qualitative rough bounds. The uniform argument at order \(M\) will not lose a derivative.


## GC-010d. Four weighted energies on the singular strip

Use \(e=d^{1/4}\). The following norms are \(H^M(q)\) on each sphere. Take the bootstrap bounds
\[
\begin{array}{c|c}
\text{quantity} & \text{upper bound}\\ \hline
 X-X_* & \lambda^{.60}\\
 U-U_0,\ B-B_0,\ W-W_0,\ \mathfrak c-\mathfrak c_0,\ P-P_0 & \lambda^{.96}\\
 \mathfrak a-\mathfrak a_0,\ \eta-\eta_0 & \lambda^{.84}\\
 \bar\eta-\bar\eta_0&\lambda^{.67}\\
 Y-Y_0-Y_1&\lambda^{1.06}
\end{array}                                                       \tag{16}
\]
These bounds start strictly by (13), for small \(a_0\), and imply \(|Y-Y_0|\lesssim\lambda^{.99}\). Their improvement follows first from the curvature estimates, then integrations. The inequalities are sphere by sphere and include no unspecified constants on the right in the bootstrap.

For \(0\le i\le3\) set
\[
 (\alpha_0,\alpha_1,\alpha_2,\alpha_3)=(.30,.80,1.50,2.25),\qquad
 w_i=\lambda^{-\alpha_i},\qquad m=\Omega^2 .
\]
Apply \((\nabla^q)^j\) for \(0\le j\le M\) to the equations of row \(i\) for the differences \(f'_i,f'_{i+1}\). Use the angular symbol displayed in (10) on the differentiated fields. Multiply the \(D_B\) equation by \(2w_i m\) times its unknown and the \(V\) equation by \(2 w_i\) times its unknown, including the fixed factors \(1/2\) for the two extreme components. Integrate on \((\mathbb S^2,q)\). At principal order there is exact cancellation under angular integration by parts. The differentiated slots use the fixed \(q\) connection and may be paired directly.

Here is a detailed check of all terms below principal order. Write \(a_i=|f'_i|\). For terms containing a curvature difference, keep the coefficient \(-(2+\mu/2-8P)\) on \(f'_0\) in the first row. Its difference from \(-1\) and all its angular derivatives through \(M\) cost \(O(d+\lambda^{.96})\). The \(\mathfrak c\) and drift commutators also cost \(O(d+\lambda^{.96})a_i\). The angular operators in (10), after commuting and integrating by parts, give errors \(O(w_i\lambda^{-2\kappa}a_i a_{i+1})\). Indeed their coefficients are functions of \(U,\mathfrak a,W\), with zeroth-order factor \(m\) in the second column. The \(H^M\) bounds control each differentiated coefficient. The worst product from commuting a first derivative is \(\partial^M U\,\partial f\) or \(\partial^M W\,\partial f\); its \(L^2\) norm is bounded by the \(H^M\) product estimate in two dimensions. A differentiated frame connection costs \(\partial^M\mathfrak a\), which is precisely why (8) was used. Curvature commutators of the fixed \(q\) derivatives are lower-order terms on the same fields.

Apart from the principal and drift terms just discussed, the monomial list (10) permits the following bounds for the *equations* before multiplication by the unknowns and weights. Use the column \(D\) for \(\mathcal D f'_i\), the column \(V\) for \(V f'_{i+1}\), and a common multiplicative factor \(C\lambda^{-.02}\). For the \(D\) column on row zero, the diagonal term is treated separately as above.
\[
\begin{array}{c|c|c}
i&D\text{ terms with a difference}&V\text{ terms with a difference}\\ \hline
0&a_1+a_2&a_0+a_1\\
1&a_1+a_2+a_3&a_0+a_1+a_2\\
2&a_2+a_3+a_4&a_1+a_2+a_3\\
3&a_3+a_4&a_2+a_3+a_4
\end{array}                                                       \tag{17}
\]
For the terms consisting of leaders and geometric coefficients alone the bounds instead are \(Ce\) times the following powers, with no extra factor:
\[
\begin{array}{c|c|c}
 i &D\text{ forcing}&V\text{ forcing}\\ \hline
0&\lambda^{-.09}&\lambda^{-.39}\\
1&\lambda^{-.04}&\lambda^{-.06}\\
2&\lambda^{.50}&\lambda^{-.04}\\
3&\lambda^{.78}&\lambda^{.48}
\end{array}                                                       \tag{18}
\]
For verification, in \(DA\) a singular leader has size \(d\lambda^{-1.001}\) with a coefficient difference from \(Y,P,\mathfrak c,B\), of order at least \(\lambda^{.96}\). The other terms on this row have only \(\nabla p_*,p_*,H R_*\). In \(Vp\) use (11). The coefficient differences multiplying the singular leader or one angular derivative of it are from \(W,U,\mathfrak a,2\nabla\log W+\eta\). The last is estimated as \(2\eta+\bar\eta\), so every such difference gains at least \(\lambda^{.67}\). For \(Dp\) all leader terms including \(Tp_*\) cost only small powers of \(\lambda\). In \(VR\) the remaining singular coefficient after (11) is from \(W,Y\) with gain at least \(\lambda^{.96}\). For \(DR\) use (14). The new errors come from coefficient changes in the angular operator on \(Q_0\), the drift on \(R_*\), and the changes in \(\mu,H,\eta,\bar\eta,F_0+F_1\) multiplying leaders. The smallest gain is \(\lambda^{.60}\). For \(VQ\) no singular leader \(A_*\) occurs. In \(DQ\) the frozen defect is zero by (14) and only \(F_1,\ U-U_0,\mathfrak a-\mathfrak a_0,\eta-\eta_0,\mu-\mu_0,P-P_0,B-B_0,\mathfrak c-\mathfrak c_0\) are needed. In particular \(2\nabla\log W+2\zeta-\eta=\eta\) in this equation. Finally subtracting \(VF_1\) in \(VF\) leaves coefficient changes with gain at least \(\lambda^{.60}\) multiplying regular leaders. This verifies (18) at order \(M\) since derivatives of the fixed leaders at \(M+1\) are available. Crucially, a coefficient change in a principal term multiplies the *leader* derivative. The differentiated remainders were handled by the common principal symbol.

For an endpoint \((\tau_*,\lambda_*)\), with \(\lambda_*\le a_0\), use the triangle
\[
 0\le\tau\le\tau_*,\qquad 0<\lambda\le\Lambda(\tau):=\lambda_*\exp(\tau-\tau_*),
 \qquad \Phi=\exp(-.02(\tau_*-\tau)).
\]
Multiply both currents by \(\Phi\). Relative to \(d\tau\,d\lambda\,d\operatorname{vol}_q\), \(D_B\) has divergence \(1+\operatorname{div}_q B\) and \(D_B\log m=-4P\). Consequently in row zero the diagonal incoming term gives bulk coefficient
\[
 2(2+\mu/2-8P)-1+\alpha_0+4P-\operatorname{div}_q B-.02
\]
on \(\Phi w_0 m |f'_0|^2\), bounded below by a fixed positive constant. The angular commutators of that diagonal term cost small multiples of this weight after integration. In every row \(-Vw_i=\alpha_i w_i/\lambda\), giving positive bulk on the second field. The \(D_B\) bulk terms on rows \(i>0\), of either sign, are absorbed by the preceding \(V\) bulk since
\[
 \frac{w_i\lambda^{-2\kappa}}{w_{i-1}/\lambda}
 =\lambda^{1+\alpha_{i-1}-\alpha_i-2\kappa}.
\]
The total effective positive bulk, up to fixed factors, is \(\Phi\sum b_i a_i^2\) with
\[
 b_0=\lambda^{-.30-2\kappa},\quad
 (b_1,b_2,b_3,b_4)=(\lambda^{-1.30},\lambda^{-1.80},\lambda^{-2.50},\lambda^{-3.25}).
\]
For every term in (17) on a row \(i\), divide the product coefficient \(w_i\lambda^{-.02-2\kappa}\) by \(\sqrt{b_j b_k}\) for the two field indices \(j,k\) in that product, including the testing field. The quotient is \(O(\lambda^{.20})\) or smaller. The tight diagonal case is \(j=k=i=3\) in the \(D\) column, with exponent \(.25-.02-2\kappa\). The tight off-diagonal cases include \(V F\) against \(a_2\), with exponent \((1.80+3.25)/2-2.25-.02-2\kappa\). This absorbs all (17) and the angular errors for small \(a_0\). By Cauchy's inequality the forcing terms in (18) cost a small fraction of the bulk plus
\[
 C e^2\Phi\sum_i \big[w_i\lambda^{-2\kappa}(\text{entry }D_i)^2+
            w_i\lambda(\text{entry }V_i)^2\big].
\]
All powers here exceed \(-1\), so the integral is \(O(e^2)\) uniformly in \(\tau_*\) by the exponential factor.

The only initial flux is at \(\tau=0\), bounded by \(Ce^2\) by (13). A lower cutoff on \(\lambda\) has vanishing flux in the limit by the finite-strip estimates. On the upper characteristic \(\lambda=\Lambda(\tau)\) the \(D\) flux vanishes. Thus for all endpoints,
\[
 \sum_{i=0}^3\left[
 \int_0^{\lambda_*} w_i\lambda^{-2\kappa}a_i^2(\tau_*,\lambda)\,d\lambda+
 \int_0^{\tau_*}\Phi\,w_i(\Lambda)a_{i+1}^2(\tau,\Lambda(\tau))\,d\tau
 \right]
 +\iint\Phi\sum_{i=0}^4 b_i a_i^2\,d\tau d\lambda
 \le C e^2.                                                   \tag{19}
\]
There is no dependence on the number of dyadic shells.


## GC-010e. Closing the angular estimates

Two elementary consequences of (19) will be used repeatedly. On any fixed \(\tau\), for \(0\le i\le3\),
\[
 \int_0^\lambda x^{-2\kappa}a_i(\tau,x)\,dx
 \le C e\,\lambda^{(1+\alpha_i)/2-\kappa}.                    \tag{20}
\]
On any \(D\)-characteristic ending at \((\tau_*,\lambda_*)\), for \(\beta+.01<\alpha_i/2\),
\[
 \int_0^{\tau_*}\exp(\beta(\tau_*-t))\,a_{i+1}(t,\Lambda(t))\,dt
 \le C_\beta e\,\lambda_*^{\alpha_i/2}.                       \tag{21}
\]
These follow by Cauchy's inequality and the powers of \(\Lambda(t)\). They hold for the full sphere norms. Angular transport by \(B\) on a characteristic costs at most \(\exp(C_M\sup |B|\,|\Delta\tau|)\) in those norms by integration by parts and the usual commutator product estimate. The same estimate holds with a matrix term bounded in \(H^M\) after adding its bound to the exponent.

First integrate (5), (8) in \(\lambda\). For \(X-X_*\) one integrates \(-mX^2-m f'_0-(m-\Omega_*^2) A_*\), with zero difference at the incoming trace. The integrand except for \(f'_0\) is bounded by \(C\lambda^{-.06}\), and (20) gives
\[
 |X-X_*|\le C\lambda^{.94}+C e\lambda^{.65-\kappa}.
\]
The \(U,B\) equations therefore have increments \(O(\lambda^{.98})\). The equations for \(\eta,\mathfrak a\) have increments bounded by \(C\lambda^{.97}+Ce\lambda^{.90-\kappa}\), using \(p=p_*+f'_1\) in (20). For \(P,\mathfrak c\) the curvature input is \(R\), giving increments \(O(\lambda^{.98})\). More precisely,
\[
 |P-P_0-P_1|+|\mathfrak c-\mathfrak c_0-\mathfrak c_1|+
 |B-B_0-B_1|\le C\lambda^{1.20}.                              \tag{22}
\]
For this refinement subtract the frozen integrands. Each algebraic coefficient error gains at least \(\lambda^{.67}\) from (16) in these three equations, including \(\mathfrak a(VB)\). The \(f'_2\) integral gains \(\lambda^{1.25-\kappa}\) by (20).

Next,
\[
 D_B\log(W/W_0)=-2(P-P_0)-(B-B_0)\log W_0
\]
with \(B-B_0\) acting as a vector field. Its data vanish at \(\tau=0\). Angular transport with growth exponent at most \(.02\) gives \(O(\lambda^{.98})\). In the \(\bar\eta-\bar\eta_0\) equation the coefficient on this difference is \(-I-Y\) plus small drift and rotation terms. The remaining sources have norm bounded by \(a_3+C\lambda^{.83}\), using (16) and stationarity. Thus (21) with \(i=2,\ \beta=.02\) and (13) give a bound \(C\lambda^{.83}+Ce\lambda^{.75}\).

Finally use (15) and subtract the incoming equation for \(Y_0+Y_1\). The linearization in \(Y\) of \(-Y-Y^2-4PY\) at \((-I,0)\) is the identity, with the positive sign. Under (16) the top-order growth exponent is bounded by \(1.02\) by smallness of \(a_0,d\) and the angular transport estimate. All terms independent of \(Y-Y_0-Y_1\) are bounded by \(a_4+C\lambda^{1.20}\) by (15), (22). In the drift difference \(B-B_0-B_1\) the differentiated field is the known \(Y_0+Y_1\). By (13), (21) with \(i=3,\ \beta=1.02\), and \(\alpha_3/2=1.125\),
\[
 |Y-Y_0-Y_1|\le C\lambda^{1.20}+Ce\lambda^{1.125}.
\]
This is why the first-order subtraction of both \(F\) and \(Y\) is useful. A direct estimate of \(Y-Y_0\) by the same incoming equation would meet the growing rate one with a source of only first order.

All bounds improve (16), with a strict margin after choosing the upper strip width small. Continuity on each finite \(\tau\) interval is legitimate by the strict-start estimates and the finite-strip bounds, which control the \(\lambda\downarrow0\) endpoints uniformly on that interval. Hence (19) and (16) hold on the full singular strip.

### Smallness relative to the full flat fields

Write \(G^\circ\) for a flat field in the chosen frame, e.g.
\[
 U^\circ=X^\circ=(1+\lambda)^{-1}I,\quad Y^\circ=-(1+\lambda)^{-1}I,\quad
 W^\circ=1,\quad B^\circ=\mathfrak a^\circ=\mathfrak c^\circ=P^\circ=0.
\]
The finite-\(\lambda\) flat corrections in (16) need not be small in \(d\). We explain why \emph{the differences from the full flat fields} are small.

First consider the regular curvature components. Integrating the \(V\) column of (10) for the residuals in \(H^{M-1}\), the derivative terms are estimated by (20), including the derivative of \(f'_3\) in \(V f'_4\). The nonderivative terms are given by (17), (18). For example the smallest power in \(Vp\) after integration is \(1-.39=.61\), and (20) on \(f'_0\) gives the larger power \(.65-\kappa\). The \(V R\) equation also has a term containing \(f'_0\). The \(VQ\) equation has \(f'_1\) and \(\nabla f'_2\), gaining \(.90-\kappa\) and \(1.25-\kappa\), respectively. In \(VF\) the diagonal coefficient is integrable, so ordinary integration with an integrating factor suffices. We obtain, writing subscripts for reduced angular orders,
\[
 |f'_1|_{M-1}+|f'_2|_{M-1}\lesssim e\lambda^{.58},\qquad
 |f'_3|_{M-1}+|f'_4|_{M-1}\lesssim e\lambda^{.84}.
\]
In \(DA\) the diagonal damping is at least \(.95\), including the small drift and coefficient commutators at order \(M-2\). Estimate the angular derivative of \(f'_1\) by the preceding bound, and use (13), (18) on the incoming characteristic. This yields
\[
 |A-A_*|_{M-2}\lesssim e\lambda^{-.10}.                      \tag{23}
\]
In particular the total \(p,R,Q,F\) are \(O(e\lambda^{-.002})\) and \(A_*\) is the only leading field whose crude upper bound fails to be integrable in \(V\). For each of our fixed nonzero seeds (14)–(15) of GC-017 do give integrability at the available orders, as also seen for the angular norm in MS-R6.

For completeness a convenient way to compare the remaining variables to the flat solution avoids any backwards growth issue for \(Y\). In the lower-order estimates we have spare angular derivatives. Use the \(VY\) equation (6), rather than the incoming one. More explicitly \(X-X^\circ-H_*\) has initial trace \((C_0-2)I/2\), and its \(V\) source is
\[
 -m(X^2-(X^\circ)^2)-(m-1)(X^\circ)^2-m f'_0-(m-\Omega_*^2)A_* .
\]
The factor \(W-W_0\) in the last term makes it \(O(d\lambda^{-.05})\). To control \(m-1\) and both torsions at the same time, work first at order \(M-2\) with the group
\[
 \eta-\eta_0,\quad\bar\eta-\bar\eta_0,\quad
 P-P_0,\quad B-B_0,\quad \mathfrak c-\mathfrak c_0,\quad W-W_0 .
\]
Except for the incoming \(\bar\eta\) equation, all \(V\) sources for the first five fields are bounded by \(C\lambda^{-.02}\) times the sum of \(e\) and the group norms. This uses bounded \(U,\mathfrak a\), the weak power bound on \(X\), and \(\mathfrak a(VB)\) in (8). The \(D_B\) source for \(\log(W/W_0)\) uses \(P-P_0,B-B_0\) as above. In the incoming equation for \(\bar\eta-\bar\eta_0\) the source is bounded by
\[
 C\left(e\lambda^{.84}+|\eta-\eta_0|_{M-2}
       +d(\lambda^{.99}+|\mathfrak c-\mathfrak c_0|_{M-2}+|B-B_0|_{M-2})\right),
\]
using (16). Let \(L\) be the supremum of the group norms divided by \(\lambda^{.60}\) on a finite interval. The outgoing integrals are at most \(C(e+a_0^{.60}L)\lambda^{.98}\). Substituting these bounds into the two incoming equations, with their initial bounds and growth at most \(.02\), gives \(L\le C e+C a_0^{.60}L\) after increasing \(C\) independently of \(a_0,d\). Thus \(L\lesssim e\). In particular \(|m-1|_{M-2}\lesssim e\lambda^{-.002}\). Integrate the displayed \(X\) equation using (23), Gronwall with integrable coefficients and (4). Then integrate \(VU,V\mathfrak a\) and finally \(VY\) at order \(M-3\), paying one angular derivative on \(\bar\eta\). This proves
\[
 |X-X^\circ|_{M-3}\lesssim e\lambda^{-.01},\qquad
 |G-G^\circ|_{M-3}\lesssim e
 \quad\text{for }G=U,Y,\eta,\bar\eta,\mathfrak a,\mathfrak c,P,B,W. \tag{24}
\]
The same integrations give \(O(e\lambda^{.55})\) for the differences of the increments of these latter fields from their flat increments. For \(X-X^\circ-H_*\) the gain on the increment after subtracting the corner value is \(O(e\lambda^{.80})\). These are lower-order statements only.


## GC-010f. Commuting the two null directions

The angular estimates are enough to control every prescribed finite number of \(D,T\) derivatives with a finite reserve of angular derivatives. In particular this does not rely on an uncommuted assertion of preservation of regularity. The null equations themselves close the induction.

Let
\[
 \mathcal G=\{U,\mathfrak a,\mathfrak c,B,W,\eta,\bar\eta,Y,P,Q,F\},\qquad
 \Delta G=(G-G_0)-(G^\circ-G^\circ_0).
\]
For each fixed integer \(k\), take \(M\ge 4k+12\), with sufficient additional orders for the qualitative and initial estimates above. For \(0\le j+b\le k\), \(L_{jb}=D^jT^b\), the following estimates hold at angular order at least \(M-4-4(j+b)\):
\[
\begin{split}
 |L_{jb}\Delta G|&\lesssim_k e\lambda^{.50}\quad(G\in\mathcal G),\\
 |L_{jb}(X-X^\circ)|+|L_{jb}p|+|L_{jb}R|&\lesssim_k e\lambda^{-.02},\\
 |L_{jb}(A-A_*)|&\lesssim_k e\lambda^{-.56}.
\end{split}                                                        \tag{25}
\]
Here \(G_0\) means the boundary value in the fixed frame, so that \(D G_0=T G_0=0\). Products with \(m=\Omega^2\) cost at most \(\lambda^{-.001}\) for any fixed number of these derivatives, with \(|L_{jb}(m-1)|\lesssim_k e\lambda^{-.002}\) and \(|L_{jb}(m-\Omega_*^2)|\lesssim_k e\lambda^{.50-2\kappa}\). For this last assertion use the \(W\) estimates at the corresponding orders. The no-derivative cases follow from (23), (24), the increment estimates there, and the curvature estimates immediately preceding (23).

Here are the details of the induction. We use \([D,T]=0\), \([D,\nabla^q]=[T,\nabla^q]=0\), keeping the angular drift as a term on the right when appropriate.

1. For derivatives of total order \(k>0\) containing at least one \(D\), the equations for \(X,p,R,Q,Y,\bar\eta,\log W,A\) give the estimates directly by applying \(k-1\) derivatives to the right sides and estimating a possible angular derivative at one lower order. For \(Q,Y,\bar\eta,\log W\) subtract the boundary equation and the corresponding flat increment equation. Those four right sides use only the group \(\mathcal G\) and angular derivatives thereof. Their exact stationary equations ensure that the increments, including the drift terms, gain \(\lambda^{.50}\). For \(X,p,R\), each term contains at most one factor from \(X,p,R\) and derivatives thereof, with coefficients from \(\mathcal G\), apart from the purely geometric terms in (6). For \(A-A_*\) the only singular products have \(A_*\) or one angular derivative of it multiplied by a difference of \(\mu,P,B,\mathfrak c\) from their boundary values. Their order is at worst \(C e\lambda^{-1-.001+.50}\). The \(HR\) product is bounded by \(Ce\lambda^{-.04}\). Thus all the powers in (25) are respected.
2. For any unknown satisfying \(VG={\cal V}_G\), derivatives of total order \(k\) including a \(T\) can be computed by applying \(k-1\) derivatives to \(TG=\lambda{\cal V}_G\). This covers all the remaining mixed derivatives, with \(\bar\eta,W,A\) already covered for mixed derivatives by step 1. It also gives pure \(T^k\) for \(X,p,R,Q,F,U,\mathfrak a,\mathfrak c,B,\eta,Y,P\), using (6) for \(Y\) and (8) for the two connection coefficients. The \(V\) equations for the group \(\mathcal G\) in this list have no \(A\) term. Thus after subtracting flat terms they have the factor \(\lambda\) times at worst \(Ce\lambda^{-.05}\), paying for \(m\), products and angular derivatives. The \(A\) and \(\nabla A\) terms in \(TX,Tp,TR\) are multiplied by \(\lambda m\). By (4) and the preceding induction level for \(A-A_*\) they cost at most \(Ce\lambda^{-.005}\). Their other terms, which may include a product of two of \(X,p,R\), have the same factor \(\lambda m\), so cannot accumulate a loss in the exponent with \(k\).
3. For pure \(T^k\log W\) use the incoming equation
\[
 D_B T^k\log W=-2T^kP-\sum_{i=1}^k {k\choose i}(T^iB)\cdot\nabla^q T^{k-i}\log W .
\]
The source is \(O(e\lambda^{.50})\) by step 2 and lower orders. The initial value is zero. The incoming growth exponent is less than \(.02\), giving the desired bound without changing the power. Then \(T^k\bar\eta\) follows by differentiating \(2\nabla\log W-\eta\), with one spare angular derivative. Finally commute \(T^k\) into the incoming equation for \(A-A_*\) after subtracting (11). The inhomogeneous terms from the singular leader gain \(\lambda^{.50}\) from \(\mu-\mu_0,P-P_0,B-B_0,\mathfrak c-\mathfrak c_0\), with their \(T\) derivatives now available. Terms involving \(T^i B\cdot\nabla^q T^{k-i}(A-A_*)\), \(i\ge1\), use the induction hypothesis. The only derivative of a curvature quantity at the same \(T\) order in the source is of \(T^k p\), already obtained in step 2. Thus the source is bounded by \(Ce\lambda^{-.56}\). The incoming damping at least \(.95\) exceeds \(.56\), so integrating along fixed \(v\) gives the stated bound from the initial estimates for \(T^k(A-A_*)\) in the proof of (13). It is important here to estimate the residual. Incoming damping alone on \(A_*\) of order \(\lambda^{-1+2\kappa}\) would be insufficient.
4. It remains to give the pure \(D^k\) estimates for \(U,\eta,\mathfrak a,B,P,\mathfrak c,F\). First use the \(VU\) integral with already controlled \(D^k X,D^kW\). For any such integral the rule is
\[
 D^k(G-G_0)(\tau,\lambda)
   =\int_0^\lambda (D+1)^k{\cal V}_G(\tau,x)\,dx .              \tag{26}
\]
This follows by changing the integral to \(\lambda\int_0^1{\cal V}_G(\tau,\lambda y)\,dy\), with \(D\) acting on \(\tau,\lambda\) together. After obtaining \(D^k U\), recover \(D^k\eta\) by angular differentiation of \(\log W\) and \(D^k\bar\eta\). Use (26) next for \(\mathfrak a,B,P\), then \(\mathfrak c\) with \(VB\) given by (5), and finally \(F\) with \(D^k Q\) and its angular derivative from step 1. In that order the integrands have no dependence on higher-order unknowns, except possible undifferentiated coefficients multiplying the field being solved for. Their differences from the flat integrands, including lower commuted terms, are \(O(e x^{-.05})\) and the undifferentiated coefficients are \(O(x^{-.05})\). In particular no \(D^k A\) is needed in (26). Gronwall gives \(O(e\lambda^{.95})\) increments in (26), which is more than required. To justify differentiation when the integrand uses \(G\) itself, compare the Volterra equation along the flow \((\tau,\lambda)\mapsto(\tau+h,e^h\lambda)\). Its kernel after changing variables to \(y\in(0,1)\) and all differentiated coefficients have an integrable majorant \(C y^{-.05}\) locally in \(h\). Differentiate successively by difference quotients. The difference from the solution of the differentiated integral equation tends to zero by dominated convergence for the known coefficients and Gronwall for the unknown. The bound on the known coefficients follows at each step from the listed previously solved fields. Equivalently one may differentiate the fundamental matrix series in these linear Volterra equations. This argument requires no transverse differentiability at the incoming endpoint.

A budget of four angular derivatives per level covers the procedure. For instance \(T^k A\) uses one derivative of \(T^k p\), itself using one derivative of \(T^{k-1}A\), and \(D^k F\) uses one derivative of \(D^k Q\), itself given by a first-order equation. The only algebraic angular differentiation for torsions at this level uses one derivative of \(D^k\log W\) or \(T^k\log W\). In (8) there are no further derivatives of \(U,\mathfrak a\). This proves (25).


## GC-010g. The regular region and Cartesian conversion

On \(\lambda=a_0\), (25) gives all desired angular and \(\partial_\tau|_\lambda=D-T\) derivatives of the deviations from Minkowski of size at most \(C_{a_0,k}e\). This also includes \(A\) by (4) and (11). To propagate the bounds through \(a_0\le\lambda\le 1\) or any fixed larger \(\lambda_{\rm end}\) in the chart, use
\[
  \xi=-\log(v/a_0),\qquad D=\lambda\partial_\lambda|_\xi,\qquad
  V=\partial_\lambda|_\xi-\lambda^{-1}\partial_\xi .
\]
Here \(\xi\ge0\), and at \(\lambda=a_0\) one has \(\partial_\xi=\partial_\tau|_\lambda\). The portion \(\xi=0\) is outflow. A direct finite-width regular energy suffices.

Use exactly (5), (8) for the geometric fields, with \(Y\) solved in the \(D_B\) direction, and for curvature take the sum of the four row systems (10) with positive weights \(m\) on their \(D_B\) equations and \(1\) on their \(V\) equations, retaining the trace-free factors as earlier. For repeated components this means adding the corresponding equations before the estimate. The angular derivatives of \(W\) occurring in those equations are always replaced by the torsion sum. This produces a first-order symmetric hyperbolic system in \(\lambda\), with no hidden derivatives in the coefficients. Indeed the angular symbol is symmetric by the pairing in (10), the \(\lambda\) matrix is positive definite with factors \(m\lambda\) or \(1\) or positive sums, and the \(\xi\) speeds lie in \([-1/\lambda,0]\). The geometric transport equations have the same speed bounds and only diagonal principal parts. Ordinary angular derivative commutators use the fixed \(q\) geometry.

For clarity on uniformity as \(\xi\to\infty\), fix any \(l\ge0\) and integrate on
\[
 l\le\xi\le l+2+\log(\lambda_{\rm end}/\lambda)
\]
times the sphere. The left boundary has nonpositive outward evolution contribution and the right boundary shrinks with speed \(-1/\lambda\), removing the possible incoming flux. Subtract the exact flat solution and commute spatial derivatives in \((\xi,\theta)\) through order \(J\ge5\). The usual product estimates are uniform on these cylinders of length between \(2\) and \(2+\log(\lambda_{\rm end}/a_0)\). Explicitly the energy is the sum of the integrals of the \(\lambda\) matrix paired against the commuted differences. Derivatives of this matrix in \(\lambda\) are bounded using the system and the inverse matrix. In the top commutator a top spatial derivative on a matrix multiplies at most a first derivative of the solution, bounded in supremum norm by Sobolev embedding. Time derivatives of commuted fields of one lower order are controlled by solving for \(\partial_\lambda\) in the system. Thus, while the \(H^J\) difference is at most a small fixed constant, one gets
\[
 E_J'(\lambda)\le C_{a_0,\lambda_{\rm end},J}(E_J(\lambda)+\kappa^2).
\]
The \(\kappa\) term allows for \(\lambda^{-2\kappa}\) in \(m\) and \(D_B\log W=\kappa-2P\). At \(\lambda=a_0\), \(E_J\le C e^2\) by choosing the reserve in (25) large enough. Gronwall and small \(d\) close the estimate independently of \(l\), and differentiation of the system recovers mixed \(\lambda\) derivatives. This proves the regular-region bounds without needing to upgrade an angular estimate on a single hypersurface to a spacetime estimate by fiat. As an a priori argument it applies on any portion of the RSR exterior under discussion. For a data-only continuation argument one would additionally check continuation of the chosen vacuum development.

Return to \(t=u+v,\ s=v-u\). In coordinates \((t,s,\theta)\) the metric is
\[
 -\Omega^2dt^2+\Omega^2ds^2+
 \gamma_{AB}\big(d\theta^A-\tfrac12 b^A(dt-ds)\big)
             \big(d\theta^B-\tfrac12 b^B(dt-ds)\big).
\]
The induced metric is \(\Omega^2 ds^2+\gamma_{AB}(d\theta^A+b^A ds/2)(d\theta^B+b^B ds/2)\), lapse \(\Omega\), and shift \(-b/2\) in angular directions. In a fixed relative neighborhood of \(t=0\), \(s\) is comparable to \(r\) and \((s\partial_t,s\partial_s)\) are smooth bounded combinations of \(D,V\). Every scaled Cartesian derivative of a Cartesian component of the spacetime metric is therefore controlled by (25) and the preceding regular energy, with one more derivative needed for \(k\). One can equally pull back each fixed-factor shell by \((t,x)=(R\tilde t,R\tilde x)\) and divide the metric by \(R^2\). The resulting coefficients in \((\tilde t,\tilde x)\) on \(|\tilde x|\simeq1\) differ from Minkowski by \(C e\) through \(n+1\) derivatives. The unit normal and the second fundamental form are smooth functions of these coefficients and first derivatives with the usual dimensional factor for \(k\). This proves (1). The original and the angular coordinates of RSR Lemma 8.2 can be identified along the slice by the specified initial choice there. No derivatives of the new shift across the singular axis are needed for this conversion.


