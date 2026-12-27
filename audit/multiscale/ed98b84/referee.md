# Independent referee 3 · Addendum for ed98b84

**27 December 2026 UTC.** I checked the assembly at ed98b845899f2b7d6e9cf83a75cd21c7cde69c11, tree cb9588774114e6bcdb07928af4cfafde1c56e5b9, relative to 2b1807f931850f128324b014f35ba2d24757e2b1. B denotes a line of manuscripts/ms/body.tex in ed98b84.

**Verdict.** I found no blocking defect in the changed theorem, GC-029, GC-030 or their use in the combined argument. The new distinctions at B47, B6220 and B6239 address my earlier wording concerns. The proof now also distinguishes the short continuation from the actual old sheet for each qualifying supplied input. I retain my previous assessment of the combined implication within the stated hypotheses, including the product class in MS-R7. One local phrasing suggestion at B6289 is given below.

## Exact scope

I froze the committed manuscript and research sources separately, checked the seven changed lines of mathematical TeX with their surrounding arguments, and reviewed the altered dependency entries. I independently ran the assembler in a separate directory. The body, regular appendix and references matched byte for byte. Recompilation with shell escape disabled agreed with each of the 200 archived pages in extracted text and rendered digest at default PyMuPDF resolution. The archived copy of my previous report in this commit is byte-identical to my own copy.

The following are SHA-256 digests. Here ms denotes manuscripts/ms, r denotes research/multiscale and prev denotes my audit2b1807f archive.

    9f78d249a85c7c1d4e29edd3d12794c47d3287e3745c26315b0fcdcd7becdd72  manuscripts/multiscale.pdf
    2509751fc73fa3ade5b876a9456cc38556da03e559d335b792d52bf64869d9e4  manuscripts/multiscale.tex
    4d770a031c5375878f5d1a46e268c0b48dabf58394d2410c4a62ea34227a3891  ms/body.tex
    5d864a76640830412d43d267dfb36be9d94f4486d418c0ecc0a00470b0e7be77  ms/comparison.tex
    ed9066a8f6ac5ed7d44348f8512f89ebc4ad6b6ddaedcc3f37cd827573a296e9  ms/introduction.tex
    1b4ea5a3a4fb75d79d012cb1b1e90a27df19cecba4e180dba14066b562050657  ms/references.tex
    f132b9b789dfab1db5d23360988f570a9145b245110b8e28a8fcb3715f776371  ms/regular.tex
    b2e855f189fad1438ca8a534f65b1a25af92fd536261f812cc983959f2528bc2  ms/assemble.py
    87e06942445b25c7fffbe83da5110e7aa78dcf7265558a52c1e38e77cec2c59f  r/MS-theorem.md
    a08725d7e840559e7f15bda0d920e4456e30648b81100ab30fcc1904fa5c9ac7  r/GC-029-theorem-scope.md
    0106d99edd67d75fd44d0f3c5e979f043926ad614721dccf05ddf6cbcb7b5536  r/GC-030-short-nonidentity.md
    85dec0befad08d7459677856407da6422428624ee6c5e0f12b7227499aeb820b  r/DEPENDENCIES.md
    9e8c0c2403b9b80512c5484b7f5a2d96438f5aeb2ee330bd7df291758ffe50cd  prev/referee.md
    63105500bb0d832a5a1a8f28d2b44bced93400d356b3fde4908ba056837d6bd0  ../auditAxial/rsr.tex
    c110ac83c4b2a9f4660f382a1ff25c1ccf0e89d0b93727381c6c3b6ffa2cd207  pages.py

## Supplied cases and mass, pp. 6–7 and 191–193

B43, 47 and 49 distinguish existence of the two direct families from conditional application to each separately supplied reference. GC-023 uses the prescribed two raw projections and axial symmetry of the true traces, leaving the first rotational harmonic free. GC-037 replaces the projections by its conformal twist and small fixed change of labels. Both retain the classical homogeneous interior, quantitative estimates with the stated order and loss choices, and geometric continuation. B6220 properly restricts the zero first harmonic conclusion to the direct constructions. For the supplied inputs I used no half-turn, high-power conformal normalization, or equality to the direct solutions.

The integrated expansion equation B2308 gives
\[
 (1+2\kappa)\int C=8\pi-2\int|\eta|^2
\]
because \(\int BC=-\int DC\). Consequently
\[
 4\pi-\tfrac12\int C+\tfrac14\int DC
 =\kappa\int C+\int|\eta|^2+\tfrac14\int D(C-2).
\]
B2397–2426 and B3514–3519 give \(D=O_\gamma(\epsilon^2)\) and a strictly positive order-\(\epsilon^2\) leading coefficient for \(\kappa\). With the supplied bound \(C-2=O_\gamma(\epsilon)\), \(\int C\) stays bounded below, and the last term is \(O_\gamma(\epsilon^3)\) as already stated in B2455–2464. This yields the upper and lower mass ratio bounds on all homogeneous cuts of the incoming front. The leading deformation of the shift is unchanged by adding an axial rotation. Thus the shear comparison also survives the supplied hypotheses. The stronger direct bound for \(C-2\) is available by GC-027h,i.

## GC-030, pp. 193–194

**Raw modes.** Use fixed original labels throughout this computation. The angle pullback in GC-037 is independent of both optical parameters. The symmetrized auxiliary prescription B2328–2340 is tensorial, so there is no need to commute any later free continuation with this change of labels. At the finite orders used here the tests give
\[
 B=\epsilon(\beta+c_\epsilon)J+O_\gamma(\epsilon^2),\qquad
 g_0-q,\ C-2,\ \eta_0=O_\gamma(\epsilon).
\]
Even an amplitude-dependent bounded \(c_\epsilon\) contributes nothing at first order since \(S_qJ=0\). All metric errors in \(S_{g_0}B\) multiply \(B\) or its derivatives. The same property holds for the errors in the torsion and frozen forcing equations. B2307 gives \(2\eta_0=(\epsilon/2)\operatorname{div}_q S_q(\beta J)+O_\gamma(\epsilon^2)\), including the needed lower derivatives.

For \(Z=tJ,\ T=S_qZ\), \(\operatorname{div}_q T=-4Z^\flat\) and \(\|T\|_2^2=8\|Z\|_2^2\). Integration by parts then gives \([S_q\alpha]_T=[\alpha]_Z\) and \([\operatorname{div}_q S_q\alpha]_Z=-4[\alpha]_Z\). The angle \(t=-\cos\theta\) has the sign of \(\beta\) on each open half, giving \(b_2>0\). Thus the normalized coefficients are \(y_0=b_2/2,\ n_0=-b_2,\ f=-3b_2/2\) with the stated errors. No limit of \(c_\epsilon\) is required.


**Projected equations.** I used the covariant cut indices of GC-028b. Exchanging the normals gives \(D'=\partial_v,\ L'=m^{-1}D\), torsion \(d\log m-\eta\), nonaffinity \(\partial_v\log m\), and opposite shear \(m^{-1}\widehat Y\). Differentiating its scalar factor cancels this nonaffinity. In the torsion transport the \(d\partial_v\log m\) terms cancel as well. These give B6281–6286, avoiding a singular radial derivative of \(m\) in the coefficient estimates.

In the incoming equation \(r\partial_u\log(rR^2)=1-2/R\), the two slots add \(2/R\), and the trace contributes \(-1/R\). In the opposite equation the derivative of \(rR^2\) cancels the two slots, leaving the trace \(1/(r+v)\). Round gradients and their deformations pair to zero with these coexact modes. The torsion divergence source has leading projection \(-4\epsilon h/r\), and \(m\theta\bar\eta\) contributes \(-2\epsilon n/r\). Removing the factor \(R\) in \(\eta\) gives the third \(-n\). This recovers all three equations and signs in (1).

**Size of the residual.** A generic positive power of the amplitude in GC-010 would be insufficient. B5504–5513 indeed sharpens the estimate to \(e=d\) here. The \(H_*\)-dependent part of the middle curvature is \(J(\widehat Y_0,H_*)\). Applying the frozen metric derivative gives the coefficient \(-(2+3\mu_0/2)\) and the term \(-J(F_0,H_*)\). The latter is \((-H_*\cdot F_0,-H_*\wedge F_0)/2\), by antisymmetry, agreeing with RSR source lines 556, 570, 572. The rest of the consistency difference is independent of \(\lambda\) and vanishes by B2782. This calculation uses the stationary identities and \(W_0=1\), available for both supplied tests. With the initial factors in B2766–2776 this permits \(d=O_\gamma(\epsilon)\) at the needed orders. B2968–2994 and the fixed regular wedge B3017–3034 apply on the rectangle since \(r\ge r_*\) and \(v_m/r_*<1/(2a_0)\).

After returning to fixed coordinate indices the frame and metric deviations are bounded by \(O_{\gamma,a_0}(\epsilon)\), the \(X\) deviation costs at most another \(v^{-.02}\), and \(m-1\) costs \(O_{\gamma,a_0}(\epsilon v^{-.002})\). Angular derivatives have the same reserves. Products discarded after projection and division by \(\epsilon\) fit \(O_{\gamma,a_0}(\epsilon v^{-.06})\). In B6289 I read “the transport operator” as the angular part \(\mathscr L-2\kappa\). Inserting “angular” would make the intended estimate explicit. The full operator including \(v\partial_v\) gives the order-\(\epsilon\) forcing. By B2610–2613 the angular part applied to \(H_*\) costs \(O(\epsilon^2 v^{-.001})\). Integration from \(a_0\) with measure \(dv/v\) preserves this weak power. The error in the constant forcing contributes at most \(O(\epsilon^2|\log(v/a_0)|)\). The initial metric symmetrization gives the flat \(R^2\) factor with a product error. These imply the stated weighted initial bound.

**Nonvanishing and marking.** On the indicated sector \(|r+v|\ge r_*\) and integration of \(|v|^{-.1}\) from zero is finite. The radial equations therefore give bounded holomorphic \(y,n\) depending affinely and boundedly on the weighted \(h\). The resulting time equation has bounded coefficients on the finite interval. The real error exponent .06 is strictly below .1, so the same radial estimates and Gronwall give weighted error \(O_{\gamma,a_0}(\epsilon)\). The limiting \(h\) retains the nonzero logarithm since \((1-1/R)h=O(|v|^{.9})\) near zero. The identity theorem supplies a fixed nonzero value on the proposed real interval. This analyticity is needed only for the limiting system.

The interior clock contributes \(1+O_\gamma(\epsilon)\) after dilation by the integrable lapse bounds of GC-023. On the exterior integrate \(m-1\) using B2994 and the regular wedge. Thus \(\Lambda>2.03>A_2\) there for sufficiently small amplitude, by B1315–1317. Nonzero projected shear implies a nonzero shear tensor somewhere in the retained interval, whereas (F) fixes \(c=q\) throughout this tail. This distinguishes the marked data for every continuation retaining the old sheet through the prescribed overlap.

## Combined implication and limits

The 42-row order is unchanged and remains acyclic. GIVEN remains an alternative input. The altered REF entry uses the algebraic cancellation already available from the corner and exterior estimates. GC-030 does not enter the production of those estimates or the completeness argument. My earlier checks remain applicable to the unchanged proofs, including UE-024, GC-040 and both sides of the MS-R7 comparison. This addendum is a review of the revision, with no fresh full verification of all preceding PDE estimates or external results. It gives no seed-only uniqueness, arbitrary rough maximality or generic spacelike instability conclusion.

*Independent referee 3, /root/focusing · 27 December 2026 UTC*

