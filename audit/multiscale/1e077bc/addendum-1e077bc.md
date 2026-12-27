# Independent referee 3. Addendum for 1e077bc

**27 December 2026 UTC.** At 02:54:12 UTC I exported local commits 71449ec4aef9182c63971b286f5655a477493df6 and 1e077bc99b8f3f3038f932753d2ad3495f0a9afe into my own work area for a change review. I examined the integrated manuscript, the associated proof and dependency changes and the new scalar/computational checks. I did not use the other referees' reports as evidence. This is a separate follow-up to the assessment of the first 119-page PDF. The earlier assessments remain unchanged.

**Finding.** No new blocking defect found in the revised deductions. The theorem for the selected family and (F) retains the earlier conditional technical assessment. The new restrictions on a different target and on comparison with a preassigned RSR exterior are substantive. They should be retained. Local symbolic tests and scalar formalizations have the limited scopes described below. The analytic arguments and extension claims still need mathematical evaluation. This is neither a formal verification of MS nor independent human peer review.

## Version check

The actual PDFs I used have SHA-256 values 38915d00a75f41300fd85f67e44ee95e515804145e2bba7a37bd05960887c26c for 71449ec and **238d348f3ad72070786c134eb0eef49ec12f12919b226dceb1ee8e99d5e2c3a5** for 1e077bc. A fresh private build of 1e077bc with shell escape disabled reproduced the extracted layout text byte for byte. All 119 pages had matching rendered pixels at 108 dpi. The earlier precommit working snapshot had one trailing space at body.tex 1556 and one at regular.tex 24 removed in 71449ec. This is the whole difference in those two sources between the earlier snapshot and that commit. Their committed hashes are fe86fc97104e76f7e3ee426b78826c6a2a6f4d4313798b811dc21b27e3b3692c and f66057571d759cd2d6638e7d05e1de659446fdb64562e2d860b77c29f58645fd. The same actual PDF was reviewed.

| 1e077bc file | SHA-256 |
|---|---|
| manuscripts/multiscale.tex | 3660de59b3b5077b45a3d85780af541375d98c7836c5c154025298398269c844 |
| manuscripts/ms/body.tex | 5228f85f2cc29f35fa0aab37b95700476f2dce5406b06a5fae07c5142d9fb993 |
| manuscripts/ms/regular.tex | f66057571d759cd2d6638e7d05e1de659446fdb64562e2d860b77c29f58645fd |
| manuscripts/ms/introduction.tex | 48f85975a515803918bf5183557bc5a77999996b47d622f1ffb5583fd35ef406 |
| manuscripts/ms/references.tex | 7254be82a38ade08103f5f7a282996b9b1116f19fe6eb663d3dfdac899c5c4d2 |
| research/multiscale/MS-theorem.md | 3c614bfbab3064e02cd6807ce1f90cc5217cf404fbda7cb0c8e68a9932a87403 |
| research/multiscale/DEPENDENCIES.md | 3a6c8969a2097fd87aa3a716ba4ce04e618da7d3fb8984d8bdf3a87bfdf3303f |
| formalization/OpticalEnd.lean | 10af91fadd7cca1bb08fd599e68dafd742dfc3a786031808c77ac0ef48bc48fa |
| experiments/verify_multiscale.py | fda07d483de8c020441414e34d463ad3721589e09321757626387211bbbf230e |

## Review of all substantive manuscript changes

The following lines refer to the **new** body.tex. The unnumbered front matter and regular appendix are textually unchanged by the commit. The new main-file setting at multiscale.tex 80 changes the bibliography alignment.


**40, 46, 79.** A different reference now requires the actual earlier geometry, timelike homothetic core with regular axis and outgoing rays through the spatial region, the stated scale margins and temporal charts, and a true \(C^1\) affine junction with locally integrable second derivatives as in (21). This closes the risk of reading the shorter list as implying these facts just from (U1). The explicit SR application already uses the stronger facts. Claim 1 now expressly requires the later \(C^8\) geometry up to the prescribed faces, \(C^7\) marking and the MS-R4 condition. The corrected assembly pointer at 79 now matches MS-2a–f.

**164, 464.** With \(m=e_1+i e_2\) and \(P_{X12}=g(\nabla_Xe_1,e_2)\), the screen projection of \(\nabla_Xm\) is \(-iP_{X12}m\). On the spin side the same coefficient for real \(X\) is \(A_X-\bar A_X\), whereas \(h_X=A_X+\bar A_X\). This gives the added \(2A_X=h_X-iP_{X12}\) before complex-linear extension. For \(m\mapsto e^{i\theta}m\), \(B_m,C_{\bar m}\) acquire weights \(+2,-2\) and the product is a scalar. In the flat lifted equation on the second row of pair one the diagonal coefficient is \(A+\bar A+\sigma=\partial_uZ^u\), by differentiating the push-forward of \(N=\partial_u\) under the affine homothety. Thus the diagonal lift gives \(N(ZP)-\partial_u Z^\theta\partial_\theta P\). A departure and return to the row has at least one \(u\) factor, preserved by conormal differentiation. This verifies the scalar choice \(P_I=Z^I\) used in 464 and compatibility on overlapping dyads.

**658, 691, 720, 750, 877, 923–931, 981, 997, 1058.** Luk's corner and strip uniqueness are now distinguished. The two comparisons can be made on shorter widths at each fixed strip launch. Only high finite classical regularity is claimed in the unrepaired collar. The identity of the raw angle at the axis agrees with GC-017e. The new symbol clarification prevents confusing \(V_b=3\) for the comparison with \(V_0=1+c_*\) for the joining level. The definition of \(G\) in (U3) retains both the weighted incoming tensor and the unweighted trace as well as the extra angular derivatives. Taking the \(u\) supremum after the angular \(L^2\) norm is exactly what the primitive and product estimates use. Reassembling those lines removes duplication without deleting the estimate. In the centre tube, \(T\le2.1\) gives strict margins below 3. Differentiating \(|\mathbf Y|/Y^0\) in the model gives \(-(q+\nu\xi_1)/Y^0\), where \(\xi=\mathbf Y/|\mathbf Y|\) is the **endpoint** direction. The strict northern transversality therefore uses the corrected direction at 997.

**1138, 1236, 1350–1356, 1507.** The raw marking and the fixed \(c_*\) are consistent. The previous ambiguity about the longer splice is resolved. Both the unchanged target germ and the true comparison collar must contain the entire interval through \(2+5c_*\) for that optional argument. For (F) one goes directly to §3. The reference to angular recovery now points to UE-002.


**1593–1608, (S0b).** In the old aligned frame, \(u\) is unchanged while \(\xi=\Phi(v,\omega)\). The new components of the angular part are therefore \(\Omega^{-1}O E_{\rm ph}D_\omega\Phi\) and \(\Omega^{-2}(\partial_v+b_{\rm ph}\partial_\omega)\Phi\). The affine components inherit \(\Omega^{-1}O,\Omega^{-2}\), without differentiation of a shifted origin. A tangential derivative of \(O\) enters the spin connection. Since \(l'=\Omega^{-2}(l-\Omega I)\) and \(m\cdot m=0\), one gets \(\widetilde C_{\bar m}=\Omega^{-2}e^{-2i\theta}C^{\rm ph}_{\bar m}\). Similarly \(T'=-n/(2\Omega)\) gives \(Q=-\Omega^{-1}e^{2i\theta}B_m^{\rm ph}\). The middle Weyl component has no rotation phase. Consequently
\[
 \widetilde W_2+\widetilde C_{\bar m}Q
 =\Omega^{-3}(W_2-C_{\bar m}B_m)_{\rm ph}.
\]
All inverse powers here occur on the regular optical overlap. This extra computation agrees with the previous correction and involves no derivative of the incoming shear.

**1833–1840, (S15).** On \(x=X\) the affine normalization gives \(\partial_s=DN=-2\nabla_g r\), hence \(dr=D\,dv=D\Omega_X^{-2}\,dx\). Differentiating \(s=(u+f+b_0)/D,\ D=U(X)+f(X,\omega)+b_0\), at fixed \(x\) gives \(Dds=du+(1-s)\partial_A f\,d\omega^A\) on the incoming sheet. Put \(\alpha=Dds=du+q_A d\omega^A+\alpha_x dx\) in the ambient chart. The eikonal equation reads
\[
 0=-(N\alpha)(L\alpha)+|e\alpha|^2
   =-(a+b\cdot q+\alpha_x)+|c+Eq|^2,
\]
where \(N\alpha\) denotes \(\alpha(N)\) and likewise for the other contractions. At the upper edge \(q=0\), the derivative along the continuation \(u=U(x)\) is \(D^{-1}(-.04-a+|c|^2)<-.02/D\). The lower edge \(s=0\) is the actual marked sheet. The signs of \(\partial_u s\) and \(\partial_x r\) give a regular product chart on the initial sheet. Compactness produces a short advance within this restarted region. The width need be positive only for the fixed \(X<1\) and fixed repair.

**1914 and 1939.** The scalar wave equation differentiated eight times uses ten metric jets, and the map equation uses nine jets of the rescaled metric and the prescribed first differential. Second and higher normal jets on the spacelike ball follow by solving for the highest normal derivative successively. The inverse map has ten controlled jets, the transformed metric nine, \(P,s,\Theta\) at least seven and \(d\) at least seven by the pullback of \(\psi d_*\) directly. This suffices for the claimed \(C^6\) fields including one transverse derivative without dividing by a vanishing conformal factor. The outer edge notation has been corrected to \(-b_0-f\).


**1973, 1983, 2051, 2055.** The reference realization still uses the fixed marked data before taking the future subsequence. MS-R4 now makes the second development's later regularity explicit up to all finite points, including its one-sided characteristic face. The marked map must be at least \(C^7\), full rank there. The regular \(C^8\) metric in compatible \(C^9\) charts has sufficient jets for the collar flux comparison. The resulting interior isometry upgrades by the connection transformation formula to the finite chart order. The separate past-endpoint assumption is retained; deriving it from a closed earlier piece requires precisely that relative closedness and the prescribed seam. The revised text should not be read as comparisons against arbitrary low-regularity far exteriors.

**2081, 2090, 3211, 3394, 3402, 3489.** These are provenance and pointer corrections. The exact bounded-shear construction of GC-018, the trace and current in UE-002 and the raw junction are the relevant arguments. The dependency graph now refers to (S0b), (S14) and (S15) and the stronger reference assumptions. The changed source-assembly script combines the lower-order comparison definition into a single paragraph. I checked the final integrated text, rather than using its source component title as evidence of inclusion.

## Ancillary checks and remaining scope

The new symbolic Python checks ran successfully in my isolated copy. These check tetrad and Weyl identities, Sachs correction, conformal curvature terms, the two front derivative cancellations and the flat current. The numerical plane-wave test at widths \(2^{-4}\) through \(2^{-16}\) gives a weighted squared norm decreasing by a factor two every three powers while the curvature integral stays \(-.3\). This is consistent with the expected \(\delta^{1/3}\) scaling. The test does not simulate the spacetime in MS.

Lean 4.19.0 with the supplied local Mathlib build accepted OpticalEnd.lean. The printed dependencies of all five queried results were propext, Classical.choice and Quot.sound. The formal results concern scalar inequalities, a barrier derivative, exclusion of a puncture under a barrier, uniqueness for a scalar homogeneous ODE and divergence of a reciprocal-square integral. They assume the inequalities, coefficient controls and regularity stated in their individual hypotheses. In particular they do not prove an Einstein evolution, regularity of a null boundary, or the geometric exhaustion of all possible exits. The modified build declarations and descriptions are consistent with this scope.

The imported mathematical inputs, source sign qualifications and limitations of the review of 71449ec remain applicable. The old baseline paper 4453d31 is separate. A further disproof attempt on extension maximality is recorded independently of this change review.

