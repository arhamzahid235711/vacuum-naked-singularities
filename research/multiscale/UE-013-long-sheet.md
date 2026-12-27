# UE-013. The original long exterior cone and the regularity needed by UE-006

Agent 1, 2026-12-27. This note extends the uniform existence and convergence test to the **long** marked cone of the corrected terminal-zero axial construction. The earlier input is the geometric construction and angular convention discussed in GC-022 and GC-023. I checked the TeX streams in arXiv:1912.08478v2 (RSR) and arXiv:2204.09891 (SR), locally ../refs/arxiv/{1912.08478,2204.09891}/main.tex. Claims concerning numbering or inconsistent factors below refer only to these sources. I do not have a separate check of the journal versions.

**Results.** There is an explicit long completion with the RSR overlap, raw tail and compatible optical constraints to which UE-006 applies. It is fixed before repair and keeps the old sheet all the way through the old terminal parameter. There is no unique completion in §8. For a preassigned completion, small angular variation together with a uniform, possibly large, finite mixed-derivative bound and nondegeneracy on the regular appended interval suffice. Mere finiteness for each parameter value does not imply this conclusion. Sections 5–6 give a test at the actual order of the conformal input and counterexamples to stronger inferences. They concern admissibility of this argument without asserting failure of instability for some other choice.

## 1. What the cited construction specifies

Let \(a_0=\underline v>0\) be sufficiently small and fixed, \(r_*=a_0^2\), and use \(u,v\) for the old double-null labels. The old \(u=-r_*\) becomes \(U=-1\) after division of lengths by \(r_*\). Reserve \(\Lambda\) for the marked vertex affine distance in these dilated units, called \(\lambda\) in MS-4F. In particular v here is the old coordinate before any change to a power label at \(v=0\).

1. RSR §5, in particular the frozen transport and Proposition 5.4 at lines 2370ff and 2437–68, prescribes the terminal-zero frozen outgoing shear on \(u=-1\), with lapse \(v^\kappa \Omega\) independent of v on that sheet. Use the geometric correction of GC-017 and GC-022 to the prescribed characteristic constraints. The new design sheet is \(u=-r_*\). Its outgoing shape at \(v=a_0\) is determined by propagation, and is not freely prescribed to be zero by the terminal condition at \(u=-1\).
2. The part through the spatial crossing and the positive regular interval up to \(v=a_0\) is the old solution. GC-010, GC-016e and GC-018 on the fixed ratio range through \(1/a_0\) give the needed ordinary estimates on \(u=-r_*,\ r_*/2\le v\le a_0\), with any required **finite** reserve. Endpoint estimates can use the one-sided limit and a spare derivative, or the closed lower rectangle at \(v=a_0\). Fix the singular strip parameter first and take the regular Gronwall constants for this finite ratio before decreasing the amplitude. The constants can depend on \(a_0\). No part of the proof replaces this sheet by (F).
3. Lemma 8.2, lines 3677–3705, changes angular coordinates by transport from \(u=-v\) along the earlier incoming generators while keeping u and v fixed. In the new labels \(\theta\) the outgoing tangent is \(D=\partial_v+b\cdot\partial_\theta\) and the shifted metric uses \(\gamma_{AB}(d\theta^A-b^A dv)(d\theta^B-b^B dv)\). Trajectories to the overlap old \(v\in[a_0/2,a_0]\) stay in the same bounded-ratio region away from both the old axis and the rough face. Ordinary ODE dependence gives estimates for the angle change and its inverse, with one derivative in reserve for the shifted coefficients. The initial angular map may include a fixed near-identity calibration from the physical directions as in GC-022/023. It is retained in all pullbacks below.
4. Definition 8.1, lines 3733–49, requires a compatible physical metric on the new outgoing face, coinciding with the old one on \([a_0/2,a_0)\). A consistent optical convention uses \(\omega=-\tfrac12\Omega^{-1}D\log\Omega\) in its displayed Raychaudhuri equation, as at RSR lines 498, 663, 4278. Literal line 3741 omits this coefficient. The geometric justification is below. The raw free family in Proposition 8.4, lines 3771–79, consists of a conformal representative \(\widehat\gamma\), lapse and shift. It equals the old shifted metric components on \([a_0/2,a_0]\), and \((q,1,0)\) for \(v\ge2\) in the new labels. The physical angular metric is \(\varphi^2\widehat\gamma\) with \(\varphi\) fixed by the constraint. The free data between \(a_0\) and 2 are not fixed. The stated smallness hypothesis uses positive **angular** derivatives. Its conclusions on \(\widehat\chi,\alpha\) involve radial derivatives.
5. Proposition 8.3, lines 3752–65, asks a finite mixed radial/angular derivative norm of the physical components through some sufficiently large \(\widetilde N\). It states finiteness. It does not give an upper bound independent of the seed amplitude. I use mixed norms only on a compact regular interval and the exact form of the tail, thereby avoiding dependence on conventions for the zero-order norm on the growing spheres. In §§6,7,9 the stated conventions combine physical tensor contractions with round volume. Under that convention a metric proportional to \(v^2 q\) has bounded zero-order tensor norm. An unnormalized global componentwise round norm instead would already diverge on a flat growing tail.
6. Lemma 10.1, lines 4284–4310, identifies the tail by round cuts. That is a statement about the geometry of the late sheet. It does not by itself control every radial derivative on the appended compact part. In the flat model on \(u=-a_0^2\) with unit lapse throughout, the radial factor before dilation is \(v+a_0^2\). The additive shift is therefore \(a_0^2\) in this model. The proof below does not require an estimate of its distance from \(a_0\) as in that lemma's prose.

## 2. Exact conversion to the vertex marking and tail slope

On the shifted sheet the affine gradient \(-2\nabla u=\Omega^{-2}D\) is geodesic with affine normalization. The generator \(e_4=\Omega^{-1}D\) consequently satisfies \(\nabla_{e_4}e_4=(e_4\log\Omega)e_4\), giving the \(\omega\) above. The regular axis marking in UE-004 fixes the multiplicative affine constant. Changes only of angles at fixed u and v do not change that normalization.

For a marked direction \(\xi\), let \(\Phi_v(\xi)\) be the shifted angle on its generator. Start with both position and affine value from the actual old cone at \(v_0=a_0/2\). Then
\[
 \partial_v\Phi_v=b(v,\Phi_v),\qquad
 \partial_v\Lambda(v,\xi)=r_*^{-1}\Omega^2(v,\Phi_v(\xi)).
 \tag{L1}
\]
The initial value \(\Lambda(v_0,\cdot)=1+v_0/r_*+O_{a_0}(\varepsilon)\) with high angular derivatives follows by the old affine origin and the regular old interval, as in GC-017e. The initial \(\Phi_{v_0}\) is close to the identity in the matching charts. Use q for the round metrics in their respective angular variables, and put
\[
 J_v=\frac{d{\rm vol}_{\Phi_v^*q}}{d{\rm vol}_q},\qquad
 \widehat R=(\det_q\widehat\gamma)^{1/4},\qquad
 \widehat c=\widehat R^{-2}\widehat\gamma .
\]
At \(v=v(\Lambda,\xi)\), the normalized marked conformal class and the actual affine factor are
\[
 c(\Lambda,\xi)=J_v^{-1}\Phi_v^*\widehat c(v),\qquad
 \phi(\Lambda,\xi)=r_*^{-1}J_v^{1/2}\,(\varphi\widehat R)(v,\Phi_v(\xi)).
 \tag{L2}
\]
The pullback is taken at fixed v **before** evaluation at the angle-dependent inverse. Differentiating the inverse cut map in a tangent to a marked cut adds only a multiple of the null generator D, which is orthogonal to the entire null sheet. This proves (L2), including the Jacobian power. In constructing the completion one prescribes \(\widehat c,\Omega,b\), solves (L1), and solves
\[
 S=\tfrac12c^{-1}\partial_\Lambda c,\qquad
 \phi''=-\tfrac12\operatorname{tr}(S^2)\phi
 \tag{L3}
\]
from the two actual affine traces on the old interval. Then (L2) determines \(\varphi\). On the overlap uniqueness gives exactly \(\varphi=1\). A positive scalar multiple of the raw representative alone has no effect on c or on the physical answer.

For \(v\ge2\), write \(\Lambda=v/r_*+d(\xi)\), \(\Phi_v=\Theta_\infty\) and \(J_v=J_\infty\). Thus \(c_\infty=J_\infty^{-1}\Theta_\infty^*q\), the shear is zero and \(\phi=A\Lambda+B\). If the raw physical tail is \(\gamma=(v+Q)^2Hq\) in the shifted labels with the positive radial factor, then
\[
 A(\xi)=\sqrt{J_\infty(\xi)\,H(\Theta_\infty(\xi))},\quad
 B(\xi)=A(\xi)\left(\frac{Q(\Theta_\infty(\xi))}{r_*}-d(\xi)\right).
 \tag{L4}
\]
Here the tilde-v clock of the round-cut statement is unrelated to the vertex marking. The additive shift drops out of A. If the source's claimed \(H=1+o(1)\) holds and the incoming calibration and angular b flow are \(C^1\)-small, then \(A=1+o(1)\) in the true marking. In particular this gives positive limiting affine slope for an actual realization with those estimates. Independently, for a positive realization with no negative expansion on its infinite affine tail, (L3) gives
\[
 1-A=\tfrac12\int_0^\infty\operatorname{tr}(S^2)\phi\,d\Lambda,\qquad
 B=\tfrac12\int_0^\infty\Lambda\operatorname{tr}(S^2)\phi\,d\Lambda.
 \tag{L5}
\]
For \(A>0\) one has \(A\Lambda\le\phi\le\Lambda\) on each generator. Thus \(A\) close to one also forces small weighted integrated shear, without yielding high radial control.

## 3. A controlled, preassigned long completion in the original family

Let \(m\) be a sufficiently high finite index, for instance \(m\ge\max(100,\widetilde N+10)\), and take the earlier regular reserve larger first. Write \(\gamma_{\rm old}=R^2c_0\) on \(v_0\le v\le a_0\), \(R=(\det_q\gamma_{\rm old})^{1/4}\). The component tuple
\[
 \mathcal V=(\log(q^{-1}c_0),\ \log\Omega,\ b,\ \log(R/(v+r_*)))
 \tag{L6}
\]
is small in \(C^m\), of size \(e\to0\) at fixed \(a_0\), from the compact pre-truncation estimates and the shift transport. To use the literal power \(O(\epsilon^{1-\delta})\) in Proposition 8.4, assume that bound on the overlap at the required orders. The sharpening in GC-022d gives \(O_\gamma(\epsilon)\) under its stated deformation hypotheses and also applies under the fixed \(O_\gamma(\epsilon)\) near-identity angular calibration. If using only the weaker GC-010 estimate, retain the actual power given there in e. The UE-006 argument needs e small, independently of its rate.

Here is a specific finite-order extension. For \(v>a_0\) take
\[
 \mathcal V_{\rm ext}(v)=\chi(v)
    \sum_{j=1}^{m+1} d_j
       \mathcal V\!\left(a_0-\frac{j}{m+1}(v-a_0)\right),\qquad
 \sum_{j=1}^{m+1}d_j(-j/(m+1))^k=1\quad(0\le k\le m).
\]
The coefficients exist by the Vandermonde determinant. Choose smooth \(\chi=1\) in a right neighborhood of \(a_0\), supported before \(5a_0/4\), and extend by zero. The formula matches all derivatives through order m, with all evaluations inside the old interval. It preserves symmetry and trace-freeness of the first component. Use \(q\exp(\mathcal V_{{\rm ext},1})\) for \(\widehat c\), exponentiate the second component for the lapse and use the third for the shift. Put
\[
 \widehat R(v)=\exp(\chi_R(v)\log(v+r_*)+\mathcal V_{{\rm ext},4}(v)),
\]
where \(\chi_R=1\) through \(5a_0/4\) and zero before \(v=1\) on its late side. The raw metric is \(\widehat R^2\widehat c\). All fields on the old interval are kept. On the late side the radial scalar creates no unprescribed angular derivatives. This gives \((q,1,0)\) already for \(v\ge1\), and therefore for \(v\ge2\). One may place the transition later within the allowed interval if desired. The input is chosen on the reference alone, once and for all.

From (L1), over the fixed regular interval and then on its tail,
\[
 \Phi_v=\mathrm{id}+O_{C^{m-1}}(C_{a_0,m} e),\qquad
 \Lambda(v,\xi)=1+v/r_*+O_{C^{m-1}}(C_{a_0,m} e).
\]
The initial calibration and the genuine affine offset are included in e here. The inverse v function is controlled by the same ODE derivatives and the positive lower bound of \(\partial_v\Lambda\). Pull back by (L2), spending one derivative on the angular map, and join to the actual old marked data on the whole regular overlap. Then \(c-q=O_{C^{87}}(C_{a_0,m} e)\) and \(S=O_{C^{86}}(C_{a_0,m}e)\) on the entire regular range from a neighborhood of the spatial crossing. The end is independent of \(\Lambda\) beyond \(L_b\), for example \(L_b=4/r_*\) in these units. The affine ODE (L3) and its ordinary differentiated equations on this fixed compact range, with the two small old initial deviations, give \(\phi-\Lambda,\phi'-1=O_{C^{86}}(C_{a_0,m} e)\) there. In particular \(\phi>0\) on the regular range and the final slope is positive. On the true early segment positivity already follows from UE-005. Equations (L2)–(L3) supply the original affine constraint and all the finite radial regularity on the compact interval. On the exact late tail one has the explicit coefficients (L4). Under physical sphere contractions and round volume as in RSR §§6,7,9, the angular powers \(v^{2j}\) are balanced by the \(v^{-2j}\) from the angular derivative indices on this tail. If the powers at line 3779 were instead contracted against a fixed unit round metric throughout, a genuinely angularly varying asymptotic slope in those raw labels could require a separate adjustment. That convention is not used here.

Thus the hypotheses of the preassigned-profile part of UE-006 hold for a long completion in the source family. In applying the result, the cone is kept through \(v=a_0\) in old units. The replacements after \(A_1=2+2c_*\) in **marked** units apply only to the approximants. They interpolate to smooth approximations of this long c, not to q. The reference remains the prescribed one. The construction of the limit spacetime and comparison with a given exterior still use the respective hypotheses and conclusions of MS-R. Nothing here turns an arbitrary claimed exterior into an identical prescription by matching only the corner.

## 4. A sufficiency test using finite radial regularity and angular smallness

This test addresses a given family beyond the particular extension in §3. Fix the compact interval \(I=[a_0/2,2]\), constants \(K<\infty,\ \nu>0\) and an integer m. Choose \(m=87\) for the original UE-006 hypotheses, or \(m=80\) for §5 below. Assume

* on I the lapse is \(\ge\nu\), the smallest raw eigenvalue is \(\ge\nu\), and the free angular derivative bounds of RSR Proposition 8.4 through order three have size \(\sigma\to0\) in round norms,
* the mixed norms \(\sup_v\|\partial_v^i\nabla_q^j(\Omega,b,\widehat\gamma)\|_{L^2(q)}\le K\) for \(i+j\le m+4\), with K and \(\nu\) independent of the amplitude,
* the old geometric overlap, its affine and angle initial values as in (L1), and the exact raw tail of §1.

The same test works when the mixed metric bound is on the physical \(\gamma\) instead and its eigenvalues are bounded below. Keep a uniform relative bound on the raw trace-free anisotropy, for instance by the same raw eigenvalue condition and angular smallness. The normalized raw and physical classes are identical. If a norm uses the physical sphere metric on I, use its fixed uniform equivalence to q in this test. Equivalence is immediate in the case of a direct upper bound and lower eigenvalue bound there.

**Proof.** The trace-free part of \(\widehat\gamma\) relative to q and the vector b are small in \(C^0\). Indeed the covariant derivative on either the trace-free symmetric bundle or the tangent bundle has no parallel kernel on the round sphere. The curvature of the unit sphere acts by a nonzero multiple of the skew infinitesimal rotation on these two bundles, hence a parallel section vanishes. The Poincaré inequality follows by compactness of \(H^1\to L^2\), and \(H^2\) embeds into \(C^0\). This argument uses only positive angular derivatives. Trace normalization with an eigenvalue lower bound now gives \(\|\widehat c-q\|_\infty\le C_\nu\sigma\), regardless of the isotropic mean radial factor. No small mean lapse is needed.

Two angular Sobolev derivatives in the mixed bound give \(W^{m+2,\infty}\) bounds on \(\Omega,b,\widehat c\). On the fixed product interpolate
\[
 \|b\|_{C^{m+1}}+\|\widehat c-q\|_{C^{m+1}}
       \le C_{K,\nu,a_0,m}\,\sigma^{1/(m+2)}.            \tag{L7}
\]
For instance extend in charts by a fixed finite-order reflection and use convolution at radius \(\sigma^{1/(m+2)}\). The low-frequency term after \(m+1\) derivatives is bounded by \(C\sigma t^{-m-1}\), and the differentiated remainder by \(C_{K,\nu}t\) from its Lipschitz norm. For weak top derivatives the same argument applies using the Lipschitz representative at the preceding order.

Solving the angle ODE in (L1) gives \(\Phi_v-\mathrm{id}=O_{C^{m+1}}(\sigma^{1/(m+2)}+e)\) on I, including the old calibration. The affine map and inverse have bounded \(C^{m+1}\) norms, since \(\partial_v\Lambda\ge\nu^2/r_*\) and \(\Omega,\Phi\) have the preceding bounds. The inverse need not be close to the affine function on the appended segment. In (L2) one derivative is spent on the angle pullback. The zeroth-order baseline q is independent of v. Thus
\[
 \|c-q\|_{C^m}\le C_{K,\nu,a_0,m}(\sigma^{1/(m+2)}+e)
\]
in the marked coordinates. Take \(L_b\) larger than a uniform upper bound on all \(\Lambda(2,\xi)\), possible by the upper bound on \(\Omega\). The marked class is constant in \(\Lambda\) thereafter. Integrate (L3) as in §3. This proves sufficiency. In particular high radial derivatives may be uniformly bounded without being small initially.

The numerical order of the required mixed bound is 91 for m = 87 and 84 for m = 80. For one preassigned profile one can also simply check the following intrinsic criterion, which avoids any smallness assumption in an auxiliary clock. Set \(P(v,\xi)=J_v^{-1}\Phi_v^*\widehat c(v)\) and
\[
 \mathscr A=\frac{1}{\partial_v\Lambda}\partial_v,\qquad
 \mathscr B_i=\partial_{\xi^i}
                -\frac{\partial_{\xi^i}\Lambda}{\partial_v\Lambda}\partial_v .
\]
In every fixed angle chart these are exactly the coordinate derivatives in \((\Lambda,\xi)\), hence commute. Bounds on words through order m on \(P-q\) are precisely bounds on \(c-q\) in the marked chart. The early regular segment and the constant tail are checked in their own regular charts. This test also works in highly varying coordinate gauges if the actual intrinsic profile is tame.

## 5. The order required by the actual conformal input

It is enough that the fixed marked normalized metric be \(W^{80,\infty}\)-small relative to q on the regular interval, with the original high regularity from the crossing through \(2+5c_*\), and exact independence of \(\Lambda\) after \(L_b\). All constants may depend on the fixed length \(L_b\) and cutoff widths. The stronger regularity of the chosen realization in §3 avoids any need to change UE-006 as stated.

To prove the weaker assertion set \(A_1=2+2c_*,\ A_2=2+3c_*,\ V_0=1+c_*,\ b_0=V_0^{-1}\) as in the manuscript. Let the regular size be \(\eta\). Use the symmetric trace-free logarithm \(H_0=\log(q^{-1}c)\). Subtract a smooth radial cutoff times its constant terminal angular field. Extend the remainder through the left endpoint using the actual regular germ and a cutoff. The remainder vanishes on a right half-line. Mollify this compact remainder in finitely many bundle coordinate charts with fixed cutoffs and projection onto trace-free symmetric endomorphisms. Mollify the constant terminal field on the sphere and restore it times the same cutoff. Thus the approximations are uniformly \(O(\eta)\) in \(W^{80,\infty}\), converge in \(C^{79}\) by the Lipschitz representatives of derivatives through 79, and are exactly constant after \(L_b+1\). Blend with the log of \(c_j^{\rm true}\) from UE-005 using the cutoff equal to 1 near \(A_1\) and 0 near \(A_2\), then exponentiate. This gives smooth normalized \(c_j\) satisfying the same estimates for all sufficiently late j, and retaining the full true overlap. On the transition interval both sides converge to the same regular reference profile.

Integrate (L3) from the genuine values and first derivatives at \(A_1\). They are small and convergent in \(C^{85}\) relative to the flat data. This matches the true metric smoothly initially by uniqueness. The direct differentiated ODE gives bounds through order 79 and convergence through order 78 in both \(\phi_j,\phi_j'\) on the fixed compact interval. There is a potential missing derivative in a pure 80th angular derivative of \(\phi_j'\). Here is its control, uniform in the mollification. Suppress j and put \(W=\operatorname{tr}(S^2)\). For a pure angular coordinate word \(\partial_\xi^I\) of length 80, the exact highest term is
\[
 \partial_\xi^I W
    =\operatorname{tr}\big(S c^{-1}\partial_\Lambda\partial_\xi^I c\big)+R_I .
\]
The coefficient 1 follows from \(2\operatorname{tr}(S\,\delta S)\). The other terms use c through order 80 alone, since dependence on derivatives in W is quadratic in first affine derivatives. All terms in \(R_I\) are \(O(\eta^2)\) in smooth round frames. In the ordinary charts the same bound follows since all terms contain two factors involving at least one affine derivative each. In the integral equation for \(\partial_\xi^I\phi'\) integrate this highest term once by parts,
\[
 \int_{A_1}^\Lambda\phi\,\operatorname{tr}
    (S c^{-1}\partial_z\partial_\xi^I c)\,dz
 =
 \left[\phi\,\operatorname{tr}(S c^{-1}\partial_\xi^I(c-q))\right]_{A_1}^\Lambda
 -\int_{A_1}^\Lambda
      \operatorname{tr}\big(\partial_z(\phi S c^{-1})\,
                                \partial_\xi^I(c-q)\big)\,dz.
\]
Every term is bounded by \(C\eta^2\). Differentiating products involving lower angular derivatives of \(W,\phi\) also costs no derivatives. The only unknown top-order term remaining under the integral has bounded coefficient W multiplying \(\partial_\xi^I\phi\). Use the equation for \(\partial_\xi^I\phi\) as the integral of \(\partial_\xi^I\phi'\) and apply Gronwall. For mixed derivatives with at least one affine derivative of \(\phi'\), differentiate the ODE at most 79 times. This gives the full \(C^{80}\) bound for the smooth approximants and a \(W^{80,\infty}\) bound in the limit. The zero order departures from the flat solution are small. Thus \(A_j-1,B_j\) are \(C^{80}\)-small, converge in \(C^{78}\), and \(A_j\) stays positive. By UE-005 on the early piece, this regular convergence and the common location of a zero-shear tail give (O1), convergence in the optical distance and \(\sup_\xi L^p_\Lambda\) convergence of shear for \(1\le p<6\), with the same vertex marking throughout. To exhibit late round cuts for the smooth approximants use uniformization of their smooth terminal sphere metrics, or smooth approximations of \(\Theta_\infty\) in (L4) with the corresponding determinant-normalized pullback when available.

Use precisely the UE-006 clock
\[
 V_j=\Lambda-1+\chi(v_j^{\rm near}-\Lambda+1),\quad
 v_{\rm opt}=V_j/V_0,\quad \lambda^\sharp=\Lambda/V_0,\quad
 x=1-v_{\rm opt}^{-1},\quad \Omega_{\rm opt}=1-x.
\]
Here \(\chi\) is the blending cutoff on \([A_1,A_2]\). This is a new clock on the outgoing cone, unrelated to a possible nontrivial lapse profile on the long sheet beyond the true overlap. It agrees with the actual optical clock before the transition, including both sides of the joining corner, and its transition is uniformly \(C^{86}\) controlled. The physical nonaffinity \(\partial_{v_{\rm opt}}\log(\partial_{v_{\rm opt}}\lambda^\sharp)\) is \(C^{78}\)-small and zero on the affine part. The compactified metric is \(C^{80}\)-small relative to the flat cut metric. On the tail it is exactly
\[
 \overline\gamma_j=
 \left[A_j+\Omega_{\rm opt}
      \left(A_jb_0+B_j/V_0\right)\right]^2c_{\infty,j}.
\]
Before the tail this follows from the preceding bounds and smooth changes on fixed compact intervals. The smoothness for each j and the small uniform input orders used by MS-5 are unchanged. This is a check of the data preparation and does not impose \(W^{80,\infty}\) regularity at the original rough face.

Conversely, on every fixed compact affine interval strictly beyond \(A_2\), any family satisfying the stated small \(C^{80}\) conformal input with precisely this affine clock has \(c_j-q\) uniformly small in \(W^{80,\infty}\), with constants depending on the interval. This follows by determinant normalization and composition with \(x=1-V_0/(\Lambda-1)\). Uniform convergence of the normalized cut metrics and weak-star compactness give the same bound for c. Thus the regularity test is locally necessary at the same order for this particular high-regularity implementation. This gives no necessity claim for other evolution estimates or for instability as a geometric property.

## 6. Two obstructions to inferring the bounds from angular derivatives alone

Use the realization of §3 with \((q,1,0)\) attained by \(v=1\). There is then a free compact interval \(1<v<3/2\) with fixed angular map and affine speed \(1/r_*\). Let T be a smooth nonzero axisymmetric trace-free q-symmetric endomorphism. For example raise one index in the trace-free Hessian of \(P_2(\cos\theta)\) on the unit sphere. Let \(\chi_0\) be a smooth radial cutoff supported in this interval and identically 1 on a nontrivial closed subinterval \(I_0\). Replace just the raw metric there by
\[
 \widehat\gamma=q\exp(f(v)T),\qquad f(v)=\beta k^{-1}\chi_0(v)\sin(kv).
 \tag{L8}
\]
Keep the shift zero and the lapse one. For \(0\le\beta\le B_*\) fixed and \(k\gg B_*/\sigma\), all the positive angular derivatives through any preassigned finite order meet a bound of size \(\sigma\). All mixed derivatives are finite. The old overlap, axisymmetry in the specified angular coordinates and raw tail are unchanged. To make the angular smallness exact with a prescribed constant, leave the corresponding margin in the overlap construction and take k sufficiently large.

The marked angular pullback on the pulse is the fixed \(\Theta_\infty\) and \(J_\infty\) of §2. Since \(\det e^{fT}=1\) and T commutes with the exponential, the exact marked shear and affine constraint in the old coordinate are
\[
 S=\tfrac12r_* f'(v)\Theta_\infty^*T,\quad
 F(v,\xi)=r_*\phi(\Lambda(v,\xi),\xi),\quad
 F'=\phi',\qquad F''=-\tfrac18\operatorname{tr}(T(\Theta_\infty\xi)^2) f'(v)^2 F .
 \tag{L9}
\]
Here the primes on F and f act in v. At \(v=1\), \(F\ge c_0>0,\ 4/5<F'\le1\). The lower bound \(c_0\) is uniform by §3. Let \(m(\beta)=\min_{1\le v\le 2,\,\xi}F'(v,\xi)\) for the linear ODE solution, which can be considered even past zeros of F. This minimum depends continuously on \(\beta\) by continuous dependence on the compact domain. At 0 it exceeds \(4/5\). For \(B_*\) sufficiently large independently of large k, \(m(B_*)<0\). Indeed otherwise \(F\ge c_0\) throughout. Choose a ray on which the coefficient \(\operatorname{tr}(T^2)\) is positive and bounded below. On \(I_0\), \(f'=B_*\cos(kv)\) and \(\int_{I_0}\cos^2(kv)\,dv\ge |I_0|/4\). Integrating (L9) then decreases the derivative by more than 1, a contradiction. For \(\beta=B_*\) no positive solution can persist globally, since either F already vanishes on the interval or its negative derivative at some positive value forces a zero by concavity.

For every \(0<\delta<4/5\) an intermediate \(\beta\) gives \(m(\beta)=\delta\). Now \(F'>0\) throughout, so \(F>0\) and \(F'\) is nonincreasing. It is constant after the pulse. The physical constraint data are global and positive with \(\min_\xi A(\xi)=\delta\). In particular no near-one slope or uniform positive lower bound can be proved from these raw angular assumptions and mere individual finiteness alone. These data violate the asserted small low-radial conclusions of the raw proposition. This is an obstruction to deriving the conclusions, without contradicting a realization that separately assumes or satisfies them.

A second example preserves the small low-radial quantities. Take \(\beta=\sigma/k\). Then \(f,f',f''=O(\sigma)\), and on the compact pulse all the corresponding angular derivatives and the outgoing shear and outgoing curvature component are small. In the unit lapse zero shift gauge the latter uses no more than the second radial derivative via the geodesic Riccati equation. The ODE gives
\[
 \|F-F_{\rm base}\|_\infty+\|F'-F'_{\rm base}\|_\infty
                       \le C\sigma^2/k^2
\]
on the pulse, and the same estimate for their terminal slope and intercept differences in old units. Thus the slope stays close to one. Yet in the interior of \(I_0\) at points \(kv=n\pi\), \(f=f''=0\), \(f'=\pm\sigma/k\), \(f'''=\mp \sigma k\). The third radial derivative of \(e^{fT}\) there is \(f'''T+(f')^3T^3\). Pulling back by the fixed well-conditioned map and converting clocks gives
\[
         \|\partial_\Lambda^3 c\|_\infty\ \ge\ c_1 r_*^3\sigma k
\]
for large k. The compact affine interval containing the pulse is fixed. One may choose k arbitrarily large even for a single preassigned reference. By the necessity argument in §5, a large enough such reference cannot be approximated in the cone topology under a preassigned small uniform \(C^{80}\) compactification bound with this precise affine clock. Every finite mixed norm of this fixed profile remains finite. Thus even low-order optical or curvature smallness supplemented by pointwise-in-seed finiteness is insufficient for the stated proof. There is no assertion here about a global RSR spacetime for these high-frequency data beyond the outgoing constraints, or about the impossibility of other instability arguments.

## 7. Scope and relation to the source estimates

The intrinsic affine class, the compact mixed-norm criterion and the explicit construction distinguish a controlled realization of the old long prescription from a universal assertion about all choices permitted by the printed raw angular hypotheses. The former satisfies UE-006, including the exact vertex marking, angular pullback and high regularity for the conformal restart. A positive slope estimate for an already verified round physical tail follows independently from (L4). The slope alone does not supply the missing radial estimates. For a convention requiring a stronger raw asymptotic roundness, see the additional adjustment of the angular map and clock in GC-024d. The arguments here have used only physical contractions and the intrinsic compactified geometry where the distinction matters.

