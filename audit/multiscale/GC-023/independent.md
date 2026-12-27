# Independent specialist assessment of GC-023

27 December 2026 UTC. Files frozen from the shared workspace on 27 December, primary pair at 03:03:32 UTC. This report concerns a proposed replacement for the interior dependency BG-I. Earlier reviews of other versions and the separate comparison note are unchanged.

## Verdict and scope

**Pass as a reduction from the specified individual conclusions of SR Theorems 9.1 and 16.1, for the raw family only.** I found no failed implication in the two GC-023 texts when read with the referenced parts of GC-011, GC-015 and GC-017. The weak axis estimate, wave change, removal argument, conormal bootstrap including the lapse normalization, and the raw seed calculation survive independent recalculation. The condensed text needs the referenced definitions and raw seed, angular transport and regular core arguments retained in the integrated paper.

**External dependency remains material.** I checked the precise statements against SR and challenged the internal proof at several points. I cannot certify an independent proof of the imported vacuum existence result. Below I give specific difficulties in that proof, including an auxiliary counterexample and a mismatch in the application of a high-mode estimate. These difficulties do not give a counterexample to the implication proved in GC-023 or to the selected theorem statements themselves. The clean unconditional content of GC-023 is the implication with the selected assertions as hypotheses. Naming an actual SR family still relies on those external assertions. I would make this distinction explicit in any public summary.

### Hashes

All hashes are SHA-256. Source lines refer to the uncompressed arXiv:2204.09891v1 TeX by Yakov Shlapentokh-Rothman. The paired GC-023 files in the two shared locations agreed.

    045b8b72ce279846de86e8124398a0f334138febb516f872974c6c996ffa74d8  GC-023-interior-input.md
    d833b2b788ec6b548ac6fb7d3ef01cc0393b73f22cff11a7feb4a0a40f14c447  GC-023-condensed.md
    279dc6844cb9808109347e16297a73d861d8aa7f791fba3020a0ec78b2e76171  sr.tex
    bdc40c6e7e7566c2b6cc66f12cd50ee04d5f735662d54f042fb51db4e001b6f8  SR.pdf
    940bf9d06c2887af592148a791f9b33bcd28b70188700a8db860496d44afca73  GC-010-spatial.md
    533c70d939e10774f910d564b5cb44cdd293d905256c88333269b2bef0134c79  int/GC-011-shells.md
    0611254d316a37739b9ecfd965deed5d64f83659277f401165ae7e6f4a34ebc7  GC-015-core.md
    155a301e430a8dae76c39d92c393a2dac9b561c15f11ee287ba6a1db44eff8db  int/GC-017-reference.md
    002830400dcc92c2b98ea2d87cd3522f1dcdb1d6e0250288863c4c57a1af5ada  int/GC-018-local.md

The prefix int/ denotes the copies of the research/multiscale integration files, used for the line numbering of these three notes. The other checked working copies differ in cross-references or whitespace.

## 1. External assertions and endpoint weights

GC-023 full 3–25, condensed 3–5. SR lines 566–77 permit increasing the finite integer first and choosing small losses afterwards. The order is important. The angular shape and its normalizing multiplier are fixed before sending the SR amplitude to zero. The norm prefactor \(E\) is then a constant times \(\epsilon=d_\gamma\epsilon_{\rm SR}\). There is no assertion of uniformity as the chosen shape degenerates.

The induced open region is \(u< v<0\) by SR 2952–61 and homogeneity is as in 2554–71. Its time direction and lapse agree with 585–87, 603–19. SR 3239–48 includes separately the split of the lapse, absolute value of \(\kappa\), and the four norms cited in GC-023. SR 3309 imposes the two indicated projections. SR 3312–16 is stated *after* the choice of the solution and quantifies over every admissible test field and tolerance. The choice \(X=\partial_\phi\) and then \(\hat\epsilon\downarrow0\) is legitimate under 574–77. Only zeroth angular order of the differentiated \(b\) and metric deviation is needed. SR 5139–41 sets the scope of 5620–22, the \({\rm Ric}=0\) assertion for that solution.

Read each *selected* term in 3244–48 separately as bounded by the displayed right hand side. The full formula has undefined indices and abbreviations, including \(k\) in 3247, a bare \(\mathscr A\) at 3244 and a three-argument checked norm at 1083. No conclusion here follows by formal manipulation of those undefined terms. No unprojected \(\ell=1\) assertion is needed. I would state the selected assertions as the precise external input to make this reading unambiguous.

GC-023 full 27–50, condensed 6–20. From SR 1008, 1019, 1026–27 an angular rank \((a,b)\) tensor gains \(R^{a-b}\) in pointwise norm. The measure in these integrals is the fixed round measure. The rotations at 841–45 span the tangent space smoothly on patches. Their Lie brackets are combinations of rotations with constant coefficients, so ordered products suffice. The round Sobolev embedding at two additional derivatives gives the claimed supremum norms.

* At the axis, 1081, 1091, 1100, 1105 have \(p_1=-1+\check\delta+j\). Thus the respective powers of \(R\) for \(l,B,g-R^2q\) are \(1-\check\delta-j,-\check\delta-j,3-\check\delta-j\). This uses the contravariant shift in 1079, 1100. Even under a covector reading of \(b\), raising the index by \(g\) and differentiating the inverse gives these powers.
* At the singular end, 1082 controls \(t+\kappa\log x\) and \(T\) of it with the plus sign. The angular-independent nature of \(t\) matters here. The supremum at 1088 controls \(h\) itself. Line 1089 has the exponents \(\epsilon_{\rm SR}^{9/10}\) and \(-1/4\) for the two distinct quantities. In particular \((-T-B)h=O(E x^{1/4})\) in the claimed angular norms.
* For \(B,\partial_v B\), 1101 at \(j=0\) uses the exponents \(0\) and \(50\check p+2\kappa+50|\alpha|\check p\). With \(|\alpha|\le s+2\), the latter is at most \(50(s+3)\check p+2\kappa\). The analogous pair at 1107–09 gives \(0,\check p+2\kappa\) for the cut-metric deviation and its derivative. All indices permit \(s\le N_2-5\). No integrable-in-\(v\) term was confused with a supremum term.

GC-023 full 52, condensed 21. There is no freedom to glue unrelated half-solutions at \(v=-1/2\). For a distributional reading the full-interval terms at 1051, 1061, 1067, 1069 control \(b,g,\mathfrak A\) in local \(H^2_v\) with angular reserve. They are explicit terms of the norms in 3244–45. Formula 1073 gives \(m=(g^{AB}\partial_vg_{AB}/2)/(\mathfrak A+2/R)\), with denominator bounded below near the cut by the half-interval estimates. Hence \(m\) has a single continuous representative, locally \(H^1_v\) and locally Lipschitz from the two derivative bounds. The metric is then locally Lipschitz across the cut. Writing second derivatives of the metric in divergence form with Lipschitz multipliers is legitimate. Smoothing on a compact band gives strong convergence of first derivatives in local \(L^2\) and convergence of products in \(L^1\). The equations below first identify weak derivatives, then continuous representatives by integration. Under the ordinary classical meaning of the imported vacuum conclusion the auxiliary argument at the cut is unnecessary.

## 2. Signs, powers and regularity of the closed system

GC-023 full 55–85, condensed 23–35. I recomputed the equations in angular **coordinate** indices. Put \(D=\partial_u+B\) at \(u=-1\). From 617–19, 2558, 2567–70 one has \(D l=(T+B)l=-2P\), \(X=(2m)^{-1}\partial_vg\), \(Y=-g+\frac12{\cal L}_Bg+vmX\), \(\zeta=-g(\partial_v B,\cdot)/(4m)\). The \(g,B,l\) equations are therefore identities. Dividing SR 653 by the appropriate lapse and using \(\omega=-\frac12 e_4 l\) gives \(\partial_v C=-m(C^2/2+|H|^2)\).

Let \(\beta_A=R_{A434}/2\). SR 677 gives
\[
 \Omega^{-1}\beta=-{\rm div}H+\tfrac12(d C+C\eta)-H\cdot\eta .
\]
The projection-to-coordinate term at SR 661 is \(+\Omega\chi\cdot\eta\), giving \(\partial_v\eta=\Omega\chi\cdot\bar\eta-\Omega\beta\). Since \(\eta+\bar\eta=2dl\), the result is
\[
 \partial_v\eta={\rm div}(mH)-\tfrac12 d(mC)+mC\bar\eta .
\]
SR 665, 674 give \(\frac14 g^{AB}R_{3AB4}=\rho/2\) and cancel the \(2\omega\underline\omega\) upon differentiating \(P=\Omega\underline\omega\). This proves the stated \(\partial_vP\), including \(+|\eta|^2/2-\eta\cdot\bar\eta\).

The shear has angular covariant degree one under homotheties, so \(\partial_uH=TH-H\). The projected incoming derivative of \(H\) is
\[
 \nabla_DH=(T+{\cal L}_B)H-H-2Y^C{}_{(A}H_{B)C}.
\]
Dividing the incoming equation SR 657 by the relevant lapse gives
\(\nabla_DH+(\mu/2-4P)H={\cal E}-C\widehat Y/2\). Inserting
\(\widehat Y=S_gB/2+vmH,\ \mu=-2+{\rm div} B+vmC\)
cancels both occurrences of \(vm C H/2\). The two-dimensional square identity is \(2H^C{}_{(A}H_{B)C}=|H|^2g_{AB}\). This leaves exactly the last row of (3) with \(+4PH\) on the right and \(+vm|H|^2g\) on the right. The same result follows by the product rule on \(mH\) in SR 2579–83. There is no additional trace correction.

GC-023 full 87–112, condensed 37. At \(x\le1/2\), \(R\in[1/2,1)\). The flat fields are \(l=B=0,\ m=1,\ g=R^2q,\ X=Rq,\ Y=-Rq,\ C=2/R,\ \mu=-2/R\) and the remaining fields in (3) vanish. The powers of \(x\) in the metric derivatives and the lapse products are harmless for a *fixed finite order*. For example
\[
 |m^{\pm1}-1|\le 2|l|e^{2|l|}
 \le C E(1+|\log x|) x^{-2|\kappa|}.
\]
Each angular derivative of a lapse exponential gives that exponential times a finite sum of products of differentiated \(l\). All products contain a deviation except the undifferentiated flat term. The cut inverse is uniformly bounded with the specified angular derivatives. The preliminary \(O(E x^{0-})\) bound through \(N_2-9\) angular orders allows at least the two derivatives for the Gauss curvature. The equations for \(g,B,C,\eta,P\) involve no negative radial power apart from these arbitrarily weak losses. Subtracting the *entire* flat equation in each case, their derivatives differ by \(O(E x^{0-})\), and integration gives (4). For instance \(\partial_v C^\circ=-2/R^2\), so the flat contribution should not be estimated with an \(E\) factor.

In particular, \(2P=-Tt+(-T-B)h\) has a limit, whose second summand tends to zero. The first summand is spherical. If \(T(t+\kappa\log x)\) had a nonzero limiting value, its integral in \(d\log x\) would diverge with fixed sign. Thus the exact constant is \(2P_0=\kappa\), independently of whether \(x^\kappa\Omega\) itself converges. This bypasses both the wrong sign at SR 5154 and the factor at 6276.

Each step in \(T\) loses at most two angular derivatives because only \(K_g\) uses a second one. Differentiating an equation \(TG=vF\) preserves the explicit \(v\) factor to every order, since \(T(vF)=v(T+1)F\). A conservative count leaves
\[
 N_2-11-2(K_*+3)\ \ge\ 2K_*+63
\]
angular orders after \(K_*+3\) steps. This exceeds the claimed \(K_*+10\). The number of product factors can be large, but is bounded in advance from that finite polynomial and inverse differentiation algorithm. Choose every elementary loss below the final loss divided by a common bound on their multiplicity. This uses the freedom in SR 566–77 only once, prior to the amplitude choice. On a compact radial subinterval the system gives ordinary derivatives by division by \(v\). In the weak formulation the zeroth variables have locally bounded angular derivatives and locally bounded right hand sides. The system gives first local weak derivatives in \(v\) and hence local continuity at the lower angular orders. Repeated differentiation then follows in the same way.

The transfer to GC-011 (3)–(4) is legitimate. The normalized angular isometry obeys a linear Volterra equation with coefficient given by \(mX\) in the appropriate index positions. This coefficient is integrable at \(x=0\). Subtracting the flat Volterra equation and using its \(O(E)\)-close initial isometry gives a difference of increments \(O(E x^{1-})\). The normalized angular and incoming connection matrices follow from the pulled-back angular connection and GC-010 (9). The expression for \(Y\) and the equations for \(Q,F\) in GC-010 (5),(7) contain only fields with limits and increments, or \(v\) times quantities of weak power growth. The flat contribution to \(F\) cancels by \(TY^\circ=-Y^\circ-(Y^\circ)^2\) in the physical screen. The extreme \(A\) comes from \(m^{-1}\partial_v X\) and algebraic terms, costing at most one power of \(x^{-1}\) after flat subtraction. The recovered orders permit these operations with reserve. The argument is one-sided up to this point and establishes no exterior matching by itself.

## 3. Axis removability, overlap and vertex marking

GC-023 full 115–128, condensed 39, GC-015 13–80. Work initially with the original axis marking. On \(u=-1\), \(\mathfrak t=2-R\) and \(|z|=R/(2-R)\). These radial variables are equivalent at the axis, with smooth forward and inverse maps of bounded derivative. Near the axis the covector \(gB\) is \(O(E R^{2-\check\delta})\), the shift square is \(O(E^2R^{2-2\check\delta})\), and the cut deviation is \(O(E R^{3-\check\delta})\). Each angular covector costs one inverse radius in Cartesian coordinates. The flat reference contributions cancel before differentiating. One Cartesian derivative costs at most one further inverse radius, including polar basis derivatives. The time derivative at unit time is \(-z\cdot\partial_z\) on homogeneous degree-zero components. Thus the bounds in GC-023 hold. There is no distribution supported at the axis in the first derivatives since the boundary term on a sphere of radius \(r\) is \(O(r^2)\). The \(L^{12}\) integral of the derivative bound requires exactly
\(\int_0^{r_0}r^{2-12\check\delta}\,dr<\infty\), true for the stated strict \(\check\delta<1/4\).

For a homogeneous degree-one candidate \(t f(z)\), the inverse-metric principal matrix at unit time is \(A^{ij}=g^{ij}-g^{0i}z_j-g^{0j}z_i+g^{00}z_iz_j\). Its flat value has minimum eigenvalue \(1-.94^2\) on the prescribed ball. The lower terms are linear combinations of \(f,\partial_i f\) with \(O(E)\) coefficients in \(L^{12}\). Therefore the perturbation has norm \(O(E)\) from \(W^{2,12}\) to \(L^{12}\), by \(W^{2,12}\hookrightarrow C^1\) in dimension three. With zero Dirichlet condition the flat operator has a bounded inverse by ordinary elliptic Dirichlet theory. The perturbed inverse follows by the Neumann series, giving the claimed estimate for \(f-(1,z)\).

The map \(z\mapsto Z=\mathbf f/f^0\) is \(C^1\)-close to the identity. On the convex ball it is bi-Lipschitz and covers the stated smaller ball. Its inverse is \(W^{2,12}\) by differentiating the inverse derivative matrix and changing variables. This also justifies composition with the \(W^{1,12}\) old metric, by smooth approximation in the spatial variable and bounded Jacobians. The factors of the spacetime Jacobian involve \(f,\partial f\) and bounded rational functions of these. Thus the wave metric \(G\) is \(W^{1,12}\)-close to flat. Interior elliptic estimates on closed subannuli, where the old metric already has the finite regular bounds, justify the ordinary coordinate identities off the axis.

The missing point in \(Z\) coordinates may be displaced. With \(p=12\), the wave equation on the punctured ball has the reduced form \(A(G,Z):\partial^2G=F\) with \(\|F\|_6=O(E)\). The degree-zero terms \(2(G^{00}Z_i-G^{0i})\partial_iG\) and the quadratic first-derivative terms have this bound. The cutoff error in divergence form is \(O(\delta^{2-3/p}\|\partial G\|_p)\), and \(\partial A\cdot\partial G\) is locally integrable. There is no point source. The strong Dirichlet solution for \(\chi(G-\eta_{\rm M})\) has \(W^{2,6}\) norm \(O(E)\), using just the \(L^\infty\) principal coefficient perturbation. The difference \(X\) of weak and strong solutions belongs to \(W^{1,12}_0\), since \(W^{2,6}\hookrightarrow C^1\). With \(\rho=(1-|Z|^2)^{-2}\), \(\partial_i(\rho A_*^{ij})=0\), hence \(\|\partial_i(\rho A^{ij})\|_{12}\lesssim E\). Testing by \(X\) is allowed by density and gives a bound \(CE\|\partial X\|_2\|X\|_{12/5}\), absorbed by the Dirichlet Sobolev inequality. This verifies the claimed identification without a Lipschitz hypothesis. Interior Schauder regularity from \(W^{2,6}\subset C^{1,\alpha}\) then gives a smooth metric in the wave chart through the axis. Its vacuum equation extends by continuity there.

On the overlap, the annular high-order estimates apply because the radii stay away from both endpoints. The affine integral and its differentiated endpoints have the required orders by the preceding conormal estimates. The interpolated chart is near the identity in \(C^1\) and in the demanded finite higher norms on the transition band. No assertion of arbitrary differentiability of the old chart at the axis is used.

In original future time \(t=u+v\), an outgoing affine vector is \(m^{-1}\partial_v\). Its old Cartesian components tend to \((1,\omega)\) as \(R\downarrow0\). The old-to-wave map has a single continuous invertible derivative at that vertex. Its differential maps the old flat coordinate tetrad to an orthonormal tetrad in the smooth metric. These vectors fix the same angles and the same unit clock. The outgoing geodesic equation therefore extends through the vertex by the existence and uniqueness theorem for the smooth geodesic ODE with the limiting position and velocity. There is no direction-dependent rescaling. The angular derivatives of the integrated lapse at the axis converge by the first bound of (2) and the exponential product rule.

## 4. Raw angular data and the order hierarchy

GC-023 full 130–159 and GC-017 16–86, 117–201. The raw rotation field has zero divergence. The integral against the axial rotation is a multiple of \(\int_0^\pi\beta(\theta)\sin^3\theta\,d\theta=0\) by oddness. The other rotations integrate to zero in \(\phi\). Consequently the \(\ell=1\) coefficients of its round curl vanish. Both seeds are smooth at the poles since \(\beta\) is constant near either pole. The projections in SR 865–73 are round and have precisely the cutoffs needed at 2974 and 3309. The \(\ell=1\) ambiguity at 2978, 3309, 4487 is harmless for these seeds. The high equation in 4490 has an extra \(R^2\), equal to one at the relevant limit. The coefficient in the unhalved \(S_gB\) agrees with 638, 816. Both projected equations include the same multiplier \(\epsilon_{\rm SR}\). There is no additional factor of two from Hodge inversion.

For clarity, incoming Raychaudhuri with the stated scaling gives \(D_{\rm in}\mu=-\mu^2/2-|\widehat Y|^2-4P\mu\) at \(u=-1\), where \(\partial_u\mu=T\mu+\mu\). Thus, with \(D={\rm div}_{g_0}B\), \(\mu_0=-2+D\), \(\widehat Y_0=S_{g_0}B/2\), one obtains
\[
 D-BD=\tfrac12D^2+\tfrac14|S_{g_0}B|^2-8P_0+4P_0D .
\]
The integral of \(BD\) is \(-\int D^2\), giving the displayed area identity. The first bound \(P_0=O(E^2)\) follows without any improved divergence. The pointwise equation then gives \(D=O(E^2)\) with one angular reserve. Replacing \(g_0\) by \(q\) in these fixed differential operators on \(B\) costs \(O(E^2)\), including their angular derivatives with reserve. On the complement of \(\ell=0,1\), \(\Delta_q+2\) has eigenvalues \(2-\ell(\ell+1)\). Inverting it on the high projection and then the ordinary Hodge system gives \(B=\epsilon B_*+\epsilon c_\epsilon\partial_\phi+O_\gamma(\epsilon^2)\), with bounded \(c_\epsilon\) and only the axial rotation allowed by invariance. No assertion that this rotation is exactly zero is required.

The independent nonzero component of \(S_q B_*\) is \(\sin^2\theta\,\beta'=a\sin\theta\), so \(|S_qB_*|^2=2a^2\). With \(A=\int_0^\pi a^2\sin\theta\,d\theta\), the numerical constants are \(P_0=\epsilon^2 A/32+O_\gamma(\epsilon^3)\) and \(2P_0=\kappa=\epsilon^2 A/16+O_\gamma(\epsilon^3)\). The divergence coefficient is \(\epsilon^2(a^2/2-A/4)\). These imply \(D/2-2\kappa=\epsilon^2(a^2-A)/4+O_\gamma(\epsilon^3)\), strictly below \(-\epsilon^2/5\) for sufficiently small fixed caps and amplitude. This is independent of the unfixed rotational coefficient. In the normalized frame the first-order deviation of \(Y_0\) is \(S_qB/2\). The angular transport derivative of that deviation is \(O_\gamma(\epsilon^2)\), since the drift and rotation connection are \(O_\gamma(\epsilon)\) and the \(T\) increment vanishes. Incoming Sachs therefore yields a nonzero \(F_0\) of size \(\epsilon/\sqrt2+O_\gamma(\epsilon^2)\) in the central band. The integrable increments already proved allow an actual ordinary negative-\(v\) nonflat cell.

For the subsequent transport the cap shape gives a negative polar meridional derivative and \(O(\gamma^2)\) derivative near the equator after removal of \(\epsilon^2\). Off those neighborhoods the meridional speed has size at least \(c_\gamma\epsilon^2\), so a forward orbit spends at most \(C_\gamma\epsilon^{-2}\) time there. This controls the positive part of the logarithmic differential growth of the forward angular flow. The shear semigroup uses that forward flow. Differentiating the tensor equation \(j\) times inserts \(\nabla B\) in the \(j\) derivative slots, acting as the pullback by the forward differential, while the two original slots have only a skew action beyond the scalar factor. With \(J\beta_*<1/100\) the triangular lower terms can lose a polynomial in time and still retain the decay rate \(\epsilon^2/8\). These semigroup constants can depend on the fixed amplitude. The independent weak-power bounds are used when uniform smallness is required.

For the hierarchy in GC-018 line 190, \(J=600\) gives \(M=5600\) and \(s=630000\). The stated data request is then at least \(2s+100=1260100\) usable orders. Sending only \(600\) derivatives into the interior would not suffice. GC-023 line 16 instead permits any larger finite budget, including (i) rotation and Hodge losses, (ii) a derivative per conormal trade in GC-017 (15)–(17), (iii) angular reserves for both characteristic faces and (iv) the overlap charts. One may exceed twice the data request plus the further finite losses when a simultaneous mixed order is needed, and then choose \(N_2\ge4(K_*+20)\). Choose the flow exponent for that maximum finite order, then the cap, seed coefficient and amplitude. This avoids a circular dependence between the shape and allowed loss. None of these arguments establishes uniform smoothness in all orders of the original SR data.

## 5. Source proof caveats kept distinct from the reduction

I did not attempt a complete audit or replacement proof of the long SR construction. The following hostile checks indicate why the external-input qualification is substantive. They refer to the checked arXiv v1 source. No inference about any amended version is intended.

### 5.1. Passing consecutive iterates to the same limit

SR 3449, 3928, 4226, 4697 and 4878 invoke a compactness or subsequence argument. At 4226 both \(i\) and \(i-1\) are explicitly replaced by the same limit. Compactness of the orbit only yields a convergent subsequence of pairs, generally with different entries. A bounded two-cycle of \(x\mapsto1-x\) on \([0,1]\) is the elementary obstruction to that inference. At 4226 the update for the triple is affine for fixed coefficients, so averaging successive iterates before passing to a weak limit offers a direct repair of that point. The lapse iteration in 3372–79 and the joint iterations involving the preceding metric and lapse are nonlinear. Averaging does not justify those substitutions. A lower-order contraction, asymptotic regularity, or a suitable fixed-point argument may supply a repair. I did not locate such a blanket justification in the source. This is a gap in the *displayed rationale*, not a demonstration of nonexistence.

### 5.2. A counterexample to a specific auxiliary identification

SR 4134–41 fixes \(\mathfrak Y={\rm curl}_q b\). Lines 4186 and 4191 prescribe \({\rm curl}_q b^{(i)}=\mathfrak Y\) and \({\rm curl}_q P^{(i)}=\xi\mathfrak Y\). Line 4243 concludes \(P=\xi\partial_v b\) on \(v\ge-1/4\). Let \(\Omega=1\), \(g=R^2q\), \(H_5=H_6=0\) and take a sufficiently small nonzero smooth, \(v\)-independent round coexact \(b\). Such data satisfy the weighted curl bounds of 4140–41, since the vector length gains \(R\) and the worst axis square is \(R^{-1+2\check\delta}\). Taking \(b^{(i)}=b,\Theta^{(i)}=0,P^{(i)}=\xi b\) for \(i\ge1\) solves 4186–4199 with the stated zero initial iterates. Every divergence in those equations vanishes, the lapse commutators vanish and \(\Omega{\rm tr}\chi=2/R\) is spherical. Yet \(P=b\ne0=\partial_v b\) on the stated band. The likely intended curl at 4191 is \(\xi\partial_v\mathfrak Y\). The original prescribed divergence equation happens to hold for this example. It falsifies the auxiliary identification as printed, not the theorem conclusion.

### 5.3. Projected curvature identities in constraint propagation

Set \(h=\mathfrak n-\eta\), \(T_2=\mathfrak n\widehat\otimes\mathfrak n-\eta\widehat\otimes\eta\), \(P_>=\mathcal P_{\ell>\ell_0}\), \(P_\le=1-P_>\) on scalars. Use \({\rm R}_4\) for spacetime scalar curvature here, so \(R=1+v\) is still the radial weight. From SR 3275, 3281, 816 and 819 one gets
\[
\begin{split}
 {\rm divdiv}\widehat{\rm Ric}
 &= (\Delta+2K)\big[\tfrac12P_>({\rm R}_4+{\rm Ric}_{34})
       +P_>(|\eta|^2-|\mathfrak n|^2)+P_\le{\rm div}\,h\big]
     +2dK\cdot h+{\rm divdiv}\,T_2,\\
 {\rm curl\,div}\widehat{\rm Ric}
 &= (\Delta+2K)({\rm curl}\,h)+2dK\wedge h+{\rm curl\,div}\,T_2 .
\end{split}
\]
The low divergence term is halved at 5338. Line 5346 reverses the first two curl indices relative to 642, uses an ordinary double divergence on the quadratic term and drops the cutoff mode in the low projection. Also, differentiating the \(R^2\)-multiple of 5332–34 and inserting 5282–85 puts \(+2R^2\Omega^2{\rm divdiv}\widehat{\rm Ric}\) on the left. Thus the corresponding explicitly displayed nonlinear remainder from this substitution should carry \(-R^2\Omega^2\) on the right, a factor missing from 5288, 5303–04. These factors matter for reading the axis powers. The unknown defined at 5290 is \(X=R^2({\rm R}_4+2{\rm Ric}_{34})\), whereas 5627–29 write the combination with only one \({\rm Ric}_{34}\).

### 5.4. High odd mode and the radial weight in SR Theorem 16.1

The unknown in 5312 is \(Y=R^3 P_>{\rm curl}_g{\rm div}_g\widehat{\rm Ric}\). The a priori powers in 5181–86 allow \(|\widehat{\rm Ric}|_g=O(R^{-1-\check\delta})\). Two normalized angular derivatives cost \(R^{-2}\). Thus at face value one has \(Y=O(R^{-\check\delta})\) and \(Y'=O(R^{-1-\check\delta})\), with the available angular derivatives. Even granting all the indicated angular estimates, this does not furnish
\[
 R^{-2p}\|Y'\|_{H^3(q)}\|Y\|_{H^3(q)}\longrightarrow0
\]
from 2111 for the \(p=+1\) invoked at 5632. The displayed powers yield only \(O(R^{-3-2\check\delta})\). The corresponding bulk weight \(R^{-p-1}\) at 2117 is also wrong for these powers. Choosing \(p=-1\) gives \(O(R^{1-2\check\delta})\) and matches the \(R|\widehat{\rm Ric}|_g\) bulk weight of 5214. This is a plausible sign repair. It does not by itself re-establish all nonlinear estimates.

There is a second check independent of that weight. Linearize the specified constraint system at the flat coefficients and take a single high coexact mode on \(q\). Write
\[
 h_c={\rm curl}_q(\mathfrak n-\eta),\qquad
 u_c={\rm curl}_q{\rm Ric}_{4\cdot},\qquad
 w_c={\rm curl}_q{\rm Ric}_{3\cdot},\qquad L=\Delta_q+2 .
\]
Then 3272 gives \(w_c=v u_c\) by inversion of \(L\), and 3275 gives \({\rm curl}_q{\rm div}_q\widehat{\rm Ric}=Lh_c\). The flat version of 3284–87 is \(u_c=h_c'+2h_c/R\). The commutator there vanishes because \(\nabla_v=\partial_v-R^{-1}\) on a coordinate one-form and \(R{\rm curl}_g=R^{-1}{\rm curl}_q\). Taking a round curl in 5282–85 gives
\[
 (v u_c+w_c)'-2u_c+\frac2R(vu_c+w_c)-2R^{-2}Lh_c=0 .
\]
Consequently \(x h_c''+4x h_c'/R+R^{-2}(L+2x)h_c=0\) with \(x=-v\). Substitution of the source's \(Y=R^{-1}Lh_c\) now yields
\[
 xY''+\frac{6x}{R}Y'+R^{-2}(L+6x)Y=0 .
\]
The flat left hand side in 5308–09 instead has factors \(8\) and \(2\) on these two radial terms. The linear terms of the stated error vanish on this mode when the curl constraint is used. Both sets of constants fit the freedom of the type III model in 1555–64. This is another reason to distinguish citing the theorem from having checked a proof of it. The formal local linearized identity alone does not produce a solution of the full boundary problem violating \({\rm Ric}=0\).

## 6. Integration recommendations

Replace the previous uses of Lemma 16.1 and Proposition 17.1 in GC-011b, GC-015 §1 and GC-017a together. The new axis derivation proves \(W^{1,12}\) in the old Cartesian coordinates and supplies exactly the weaker input needed in GC-015 §§2–4. It does not claim a Lipschitz bound there. Keep the raw marking and the qualitative fixed-amplitude limits separate from the uniform power bounds. Do not transfer this verification to the optional conformal normalization, the whole of SR §18 or any assertion concerning all named backgrounds.

The conditional conclusion for MS is independent of the internal source defects listed above whenever the chosen reference supplies the stated interior hypotheses. A completely independent unconditional nonemptiness argument would have to provide those hypotheses by a different construction or substantiate the imported existence theorem.
