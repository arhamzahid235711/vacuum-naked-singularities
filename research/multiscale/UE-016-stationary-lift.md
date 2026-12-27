# UE-016. Uniform stationary angular estimates for the exact input ball

Agent 1, 27 December 2026. This is the positive-side estimate requested for the fixed original GC-017a seed problem. Inputs are the existing low-order homogeneous cap of UE-014 and its common affine gauge and the input traces described below. Neither a high-order existence theorem for the cap nor high ordinary bounds on its transverse derivatives are assumed. All angular orders below are finite and fixed before smallness. This note uses the signs of MS-2a and (G1)–(G4).

## 1. Statement

Use the canonical q-screen at \(u=0\) of UE-014, transported parallel to \(N=\partial_u\). The angular chart is fixed, its labels constant along N. In this gauge the positive-side fields are exactly homogeneous; this follows from the homothety, the screen formula at the boundary and uniqueness for parallel transport with integrable coefficients along N. A rotation depending on \(v,\omega\) from the original launch prescription may be necessary before this statement. The affine origin of u is the front. Set
\[
                s=u/v,\quad s_1=.14,\quad r=1-s,\quad
                        p=2/3,\quad d=1/6.
\]
Evaluate homogeneous quantities at \(v=1\), equivalently use \(vE,vb,c,a\), v times each orthonormal connection, \(v^2 W_h\), and suppress tildes. Thus N on a dimensionless field at \(v=1\) is \(\partial_s\). Put \(D=s\partial_s\). Let \(S=L^2((0,s_1)\times\mathbb S^2,ds\,dA_q)\), \(M=L^\infty_s L^2_\omega\). A subscript j on these norms means angular derivatives through j on the listed fields. Define
\[
 \lambda_0=s^p,\qquad \lambda_1=1,\qquad
 \lambda_2=\lambda_3=\lambda_4=s^{-1/4},\qquad
                    E_j=\sum_{i=0}^4 S_j(\lambda_i W_i).
                                                                  \tag{S1}
\]
The same letter E with angular frame indices denotes the frame block. Write \(p_X=P_X-P_X^q\) for the skew screen connection with the pullback of the q-connection subtracted in the angular projection of X. In a local oriented round frame this means \(P^q_{Xij}=\omega^q_{ij}(X^\omega)\). It is an intrinsic tensor difference under the fixed q transitions. Angular differentiation below uses the fixed round connection and its spin connection, or the equivalent lifted round rotations. Write \(\Delta\) on a field for subtraction of its flat polar value at the same s, and set \(\tau=\operatorname{tr} n\). The relevant geometry norm is
\[
 \begin{split}
 G_j={}&M_j\big(\Delta E,b,c/s,a/s,h_i,h_L,p_{e_i},p_L,
                     \Delta l,\ s^{-3/4}l_{Li},\Delta\tau,\ s^d\Delta n\big)\\
       &+S_j(\nabla_q n,\nabla_q l)
                        +M_j(\nabla_q\tau,\nabla_q\widehat l).
 \end{split}                                                       \tag{S2}
\]
Here \(\widehat l\) is only the symmetric trace-free part, since l may have twist. The flat values are \(E=r^{-1}I,\ n=-r^{-1}I,\ l=r^{-1}I\), zero b, a, c, h and p. Including the full connection in local fixed frames in (S2) is equivalent by the E and b bounds. In particular \(\partial_\omega^{j+1}\tau,\partial_\omega^{j+1}\widehat l\) are bounded in M and \(n,l\in L^2_s H^{j+1}_\omega\) after the lift.

Let \(A_j\) be the sum of the \(H^j\) norms of the regular geometry deviations in (U1) at \(s=0\), plus \(\|\tau(0)+2,\widehat l(0)\|_{H^{j+1}}\). Here \(c=a=l_{Li}=0\) there. Put
\[
 \begin{split}
    B_j&=\|(W_2-\mathcal P,W_3,W_4)|_{s=0}\|_{H^j},\qquad
    F_j=\|\widehat l(0)\|_{H^{j+1}},\\
    \mathcal P&=C_{\bar m}B_m,\quad
    C_F=C_{\bar m}|_{s=0},\qquad \mathcal P_F=C_F B_m .
 \end{split}                                                       \tag{S3}
\]
These letters for norms should not be confused with the spin coefficients \(A_X,B_X,C_X\). Use the scaled \(C_F\), i.e. the physical field propagated constantly along N, scaling with degree \(-1\) under homothety. The fields \(W_2-\mathcal P,W_3,W_4\) at s zero mean their regular traces. No separate \(W_0,\widehat n\) trace at high order is required.

Assume the uniform low-order cap estimates from \(k_0=300\) of UE-001–004, GC-013a and UE-014, with small bound e, including regular overlaps and a homogeneous regular Cartesian core. The symbol e can be bounded by a constant times the small fixed input radius, independently of twist amplitude. For the low-order estimates use the whole region through \(s=1/5\) and the core, with the usual scale units. Assume for a fixed integer \(K\gg 100\) the actual traces satisfy \(A_K+B_K\le d_*\) small. A convenient input for the exact-seed application is, in addition,
\[
             B_{K-1}+F_K\le C_*\epsilon                            \tag{S4}
\]
with constants independent of the nonzero amplitude \(\epsilon\) as it decreases. The k of the ensuing estimate can be as large as this K, regardless of the order used to construct the original cap. The smallness of e and \(d_*\) may depend on K. In particular no constants growing with K are absorbed after the amplitude or small ball has already been fixed.

**Conclusions.** On \(0<s\le .14\),
\[
 \begin{split}
        E_j+G_j &\le C_K(e+A_K+B_K),&&0\le j\le K,\\
        E_j &\le C_K\big(B_j+F_K(e+A_K+B_K)\big),&&0\le j\le K .
 \end{split}                                                       \tag{S5}
\]
The initial curvature norm \(B_j\) includes order zero. In particular \(E_{K-1}\le C_{K,*}\epsilon\) under (S4), even with a small input geometry independent of \(\epsilon\). The bound for \(E_K\) has the actual \(B_K\) term. No unproved gain at the top curl or Gauss trace is assumed. The low core intrinsic curvature and every fixed number of its derivatives on a compact timelike chart through \(s=.14\) are bounded by \(C_j(B_0+F_1 e)\). This last fact implies that the same low estimate can be used at every inductive order. The estimates are a priori bounds and angular regularity of the already existing cap. No angular smoothing of the solution itself is used.

## 2. Intrinsic angular notation, exact correction and radial equations

All intrinsic angular operations on the abstract q-screen are \(SO(3)\)-equivariant. In particular \(E\) maps that screen to the coordinate sphere. Covariant differentiation on screen components by \(e_i\) consists of the q-derivative in direction \(E_i\), \(c_i\partial_s\), and the tensor action of \(p_{e_i}\); the analogous L formula includes \(b\) and \((a-s)\partial_s\) at \(v=1\), together with the scaling degree. Subtracting the q-connection from \(P_X\) causes no extra derivative in the N equations. Indeed \(N X^\omega=-n_{Xi}E_i\), so
\[
       N(P_X-\omega^q(X^\omega))
              =R_{\rm screen\, N X}-n_{Xi}p_{e_i}.                 \tag{S6}
\]
Use the order of screen indices in (G2) on the curvature term. Likewise in a spin component the round part of \(A_X\) is absorbed by the fixed unitary spin derivative. One can verify these expressions at a q-normal frame at the given angle; both sides are intrinsic. Any constant scalar multiple of the identity and the orientation form are angularly parallel. These conventions remove the apparent order-one commutators of an uncorrected polar connection.

The new correction keeps only the **front** outgoing shear in the multiplier on \(B_m\). The spin equations (2),(3) of MS-2a yield at \(v=1\)
\[
 \begin{split}
  -C_{\bar m}W_0
     &=N\mathcal P_F+\tau\mathcal P_F-(C_{\bar m}-C_F)W_0,\\
  C_{\bar m}-C_F
     &=-\tfrac12\int_0^s\sum_i n(\bar m,e_i)l(e_i,\bar m)\,ds',\\
  D\mathcal P_F&=-s C_F W_0-s\tau\mathcal P_F.
 \end{split}                                                       \tag{S7}
\]
All products here use fields at the same angle. The flat term in the integral vanishes. The low geometry bounds give \(C_{\bar m}-C_F=O(e s^{1-d})\), including low angular derivatives. Consequently \(\mathcal P-\mathcal P_F=O(e^2 s^{1-2d})\), so \(W_2-\mathcal P_F\) has exactly the trace in (S3). The nonzero leftover in the first line has weight \(s^{1-d}\), better than \(s^p\) by \(s^{1/6}\). This correction is essential for a bound proportional to the small twist or curvature when a fixed tilted flat background has nonzero shear away from the front. Use \(W_2-\mathcal P_F\) only in pair one, in both rows, and leave every other pair unchanged. The first row of this pair has the added source \(m\mathcal P_F\). There is no derivative \(L\mathcal P_F\).

Here are explicit radial equations for use solely in the angular commutators. In this paragraph use the uncorrected components \(W_i\) and put \(X_i=DW_i\). Write \(m=E_m\nabla_q+c_m\partial_s\) at \(v=1\), and write \(T^q\) for the algebraic \(T\)'s after the round spin terms have been moved into \(\nabla_q\). The first Bianchi row at 0 and the four second rows give
\[
 \begin{split}
 (1-a/s)X_0+(c_m/s)X_1
    &=-2W_0+b\nabla_q W_0-E_m\nabla_q W_1-T^q_{L,0}+T^q_{m,1},\\
 X_{i+1}&=\bar c_m X_i+s\bigl(\bar E_m\nabla_q W_i
                                      -T^q_{\bar m,i}\bigr),\quad 0\le i\le3 .
 \end{split}                                                       \tag{S8}
\]
The first coefficient after using the next line is \(1-a/s+|c_m|^2/s=1+O(e)>1/2\). In the weighted variables \(\lambda_iX_i\) the whole left matrix differs from the identity by \(O(e)\) with the available low angular orders, since
\[
  (\lambda_0/\lambda_1)|c_m|/s\lesssim e,\quad
  (\lambda_1/\lambda_0)|c_m|\lesssim e s^{1-p},\quad
  (\lambda_2/\lambda_1)|c_m|\lesssim e s^{3/4}.
\]
The remaining ratios with \(\bar c_m\) are \(O(es)\). On the right, after the weights are distributed, every coefficient multiplying a weighted W or \(\nabla_q W\) is bounded. For example \(s\lambda_2/\lambda_0=s^{1/12}\) for \(C_{\bar m}W_0\) in the second row at one. The derivative terms have ratios \(\lambda_0/\lambda_1=s^p,\ s\lambda_{i+1}/\lambda_i\le1\). In \(T^q\) any incoming singular factor costs \(s^{-d}\). In the first line \(B_mW_2\) also has \(s^{p+1/4}\), and in the second lines the \(B_{\bar m}\) coefficient is the regular \(\tau/2\). This verifies the bounded-matrix description
\[
          (I+M_1)\mathbf X=M_2\nabla_q\mathbf W+M_3\mathbf W
                                                                  \tag{S9}
\]
where bold fields include their weights. Each matrix is the sum of a fixed smooth angularly invariant model depending only on s and angularly small deviations with \(M_j\) controlled by \(G_j\) at any available order. Only bounded scalar weights in s occur. Equation (S9) implies, by low-order angular differentiation through \(j-1\),
\[
             \|\mathbf X\|_{L^2_s H^{j-1}}\le C_j E_j
                                                                  \tag{S10}
\]
when the indicated \(G_{j-1}\) and lower pointwise controls are small, \(j\ge4\). For instance the weighted matrices and the inverse are uniformly bounded in \(H^{j-1}\), an algebra; the norm of each matrix includes its flat part. At the very low orders use the ordinary \(C^4\) coefficients instead. This recovers radial derivatives without any elliptic inversion at the front. It will next be used also at a regularized unknown order.

## 3. Uniform low curvature bound from the full current

Temporarily take \(S,M\) on \(0<s\le1/5\), and use the existing small geometry at a fixed number of low orders there. In the whole homogeneous positive region between \(V^-=1\) and \(V^-=2\) use the uncommuted current of UE-002. In the annulus the angular representation is
\[
     \frac{H(s)}v\sum_{i=0}^3 k_i J_i,\qquad
 H=1-\lambda_* \sqrt{s},\quad
 (k_0,k_1,k_2,k_3)=(u^2+\mu v^2s^{4/3}\chi,2u^2+v^2,u^2+2v^2,v^2),
                                                                  \tag{S11}
\]
with its fixed small constants, and \(J_i\) as in (4) of MS-2b. The second component in pair one is \(W_2-\mathcal P_F\). The uncorrected homogeneous spinor product gives the usual model conformal identity. In flat space \(\operatorname{div}J_0=6|W_1|^2/(v-u)\); the uncropped part of the \(L\)-derivative of \(\mu v^2s^{4/3}\chi\) is \(2/3\) times this weight divided by v. Thus the derivative of \(1/v\) retains a strictly negative coefficient on the modified first entry; the cutoff derivative and N derivative are absorbed for sufficiently small \(\mu\). The derivative \(NH=-\lambda_*s^{-1/2}/(2v)\) gives the \(s^{-1/2}\) terms in (S1). These are exactly the model sign and weights used in UE-002.

For this uncommuted application quantify the changes to that calculation. \(a,c=O(es)\), so moving a radial derivative of a multiplier into L or m makes only small errors in the same bulk. The divergence coefficients of \(L,N,m\) depend only on regular entries including \(\tau\), and the skew angular terms cancel as in MS-2b. All Bianchi products with a singular incoming shear above pair zero multiply entries of index at least two, hence \(s^{-d}\) is covered by \(s^{-1/4}\); pair zero carries its weight. The \(C_LW_0\) term uses \(s^{3/4}\). In pair one use (S7); the leftover has \(S\)-bound \(Ce E_0\) on the enlarged interval. The correction satisfies
\[
   S(s^{-1/4}\mathcal P_F,\nabla_q\mathcal P_F,D\mathcal P_F)
        \le C F_1(e+E_0) .                                      \tag{S12}
\]
For the first two terms use the pointwise-in-angle low bounds on \(B_m,\nabla_q B_m\) with the power \(s^{-d}\), the fixed angular front norms and \(2d+1/2<1\). For the third use the last line in (S7) and a low \(C^0\) bound on \(C_F\) against \(sW_0\). More precisely the latter term is bounded by \(C e E_0\), or by \(C F_1 E_0\) if the front shear is controlled in \(H^2\) since \(F_1=\|\widehat l(0)\|_{H^2}\). The first-row \(m\mathcal P_F\) is covered by these estimates. The second row with the correction has only \(\tau\mathcal P_F\) in addition to the stated leftover. In the model algebraic terms the replacement of one entry costs \(C S(s^{-1/4}\mathcal P_F)(E_0+S(s^{-1/4}\mathcal P_F))\) by Cauchy–Schwarz. Thus all errors have size \(Ce E_0^2+C F_1 e E_0+C(F_1 e)^2\) after increasing constants.

Use the ordinary physical curvature current in the core without comparing two metrics. In a near-Cartesian orthonormal tetrad there the model vectors are \(T=2e_0\),
\(K=\frac12((Y^0)^2+|\mathbf Y|^2)e_0+Y^0 Y^i e_i\).
Use the scalar \(H/V^-\) of UE-002, continued to a constant H past ratio \(s=1/4\). In the core these deformations differ from the flat conformal ones by \(O(e)\) in unit scale. The timelike derivative of \(1/V^-\) for \(Q\le2/3\) is strictly coercive since K is uniformly timelike there, and \(H\)'s extra derivative has size \(C\lambda_*\). On the annular part of \(Q\le .70\) the same negative sign follows from the \(dv\) term and \(NH\), with \(\mu=0\). Blend the currents on \(.68<Q<.69\), where \(Y=(v+u,(v-u)\omega)\), \(V^-=v\) and H agrees. Their uncorrected Weyl tensors are the very same physical tensor. The vector comparisons cost \(O(e)\) times its squared norm, and the correction costs (S12). Thus the partition error satisfies the identical bound with the full low norm \(\mathcal E_0\), consisting of the enlarged annular norm plus the unweighted physical \(L^2\) norm on the regular core \(Q\le .70\). The combined bulk controls this full square because the norms on the regular overlap are uniformly equivalent. No tube or derivative of a chart difference is present in this calculation.

The two \(V^-\)-fluxes cancel **exactly** by homogeneity. The physical vector entries of the current scale with degree \(-3\), and the contracted volume contributes degree 3 on the hypersurfaces, including the spacelike portions. Alternatively \(\delta_d^*(\iota_{\mathcal J}d{\rm vol}_g)=\iota_{\mathcal J}d{\rm vol}_g\), which also applies at the null part. The multipliers and partition depend on ratios and have the stated degree. The formula is valid on a truncated strip \(s\ge\eta\) before removing the front cutoff. Only the incoming front flux remains. Its regular second entries are exactly those of \(B_0\), with metric densities uniformly bounded. Every other term vanishes on a common sequence as \(\eta\downarrow0\), by the estimate in §8 below or the stronger low-order powers already proved. We obtain
\[
         \mathcal E_0^2\le C B_0^2+Ce\mathcal E_0^2
                       +C F_1 e\mathcal E_0+C(F_1 e)^2,\qquad
         \mathcal E_0\le C(B_0+F_1 e).                           \tag{S13}
\]
Here the weights on the annular \(L^2\) norms at \(v=1\) and the integrated shell norms differ only by bounded factors, since all fields are exactly homogeneous. In particular this controls the curvature on a fixed compact regular band around \(s=.14\), although its metric coefficients need only be small with size e.


## 4. Curvature at the regular terminal cut

The cut \(s_1=.14\) satisfies \(Q=.86/1.14<.755\) in the exact polar Y-chart. It lies strictly inside the homogeneous wave chart of UE-014, as do all the angular points of a small open ratio band about it. We recall the quantitative estimate needed here. In degree-one harmonic coordinates \(y\), the homogeneous metric components \(G(z)\), \(z=\mathbf y/y^0\), satisfy a uniformly elliptic reduced vacuum system at \(y^0=1\) with principal matrix
\[
     G^{ij}-G^{0i}z_j-G^{0j}z_i+G^{00}z_i z_j=I-z\otimes z+O(e).
\]
The known regular low chart bounds and that equation give uniform \(C^j\) bounds for every fixed j on \(|z|\le.84\), by interior elliptic estimates. There is no loss at \(z=0\) since the cap is regular there. Intrinsic curvature satisfies the vacuum wave equation \(\Box_g{\rm Rm}={\rm Rm}*{\rm Rm}\), where the right denotes a finite sum of metric contractions. Indeed apply a raised covariant derivative to the cyclic differential Bianchi identity, use the vanishing divergence in the two terms with its contracted derivative, and commute derivatives once. Thus \(U=(y^0)^2 {\rm Rm}_{\rm coord}\) satisfies at \(y^0=1\) a linear elliptic system for its components with the preceding scalar principal matrix. The first- and zeroth-order coefficients are smooth functions of \(G,G^{-1}\), its first two derivatives, z and one factor of U in the quadratic term; all have uniform bounds to every fixed order. The degree \(-2\) law for coordinate curvature enters only in the lower-order terms. Interior \(H^j\) estimates on nested balls and Sobolev embedding in dimension three give
\[
       \|\nabla^{\le j}{\rm Rm}\|_{L^\infty(|z|\le .78,\,y^0=1)}
                  \le C_j\|U\|_{L^2(|z|\le .81)}\le C_j\mathcal E_0.
                                                                  \tag{S14}
\]
For the final inequality integrate the homogeneous tensor on \(1\le V^-\le2\) along the time variable at fixed z. In this chart \(V^-=y^0 m(z)\) with m uniformly bounded above and below. The Jacobian has the bounded angular density times \((y^0)^3\), so the integral of \((y^0)^{-4}\) against it is comparable to \(\log 2\). The region \(|z|\le.81\) lies at \(Q<.83\); the annular weights there are bounded above and below by positive constants away from \(s=0\), and the rest lies in the core. This proves the comparison with \(\mathcal E_0\). Scaling at each point of \(s=s_1,\ v=1\) changes only a bounded factor. Use uniform equivalence of fixed Euclidean component norms in the low regular frames here.

At the cut assume \(G_{j-1}\) already known and small. Then the angular components of every true curvature spin field satisfy
\[
                       \|W_i(s_1)\|_{H^j}\le C_j\mathcal E_0 .
                                                                  \tag{S15}
\]
Indeed at fixed s,v an angular tangent is \(T_A=(E^{-1})_A^i(e_i-c_i N)\). Its frame coefficients are in \(H^{j-1}\) with bounded inverse margin. The physical connection in direction \(T_A\) uses only \(E^{-1}\) and the frame connections, since the N connection vanishes. These entries have \(H^{j-1}\) bounds, including n since \(s_1>0\). Differentiate the frame components of \(\nabla^a{\rm Rm}\) in \(T_A\): the result is a contraction of the displayed coefficients with \(\nabla^{a+1}{\rm Rm}\), plus the connection times \(\nabla^a{\rm Rm}\). Induction through j and the \(H^{j-1}\) multiplication inequality give (S15) from (S14). For the first few orders use the available pointwise coefficient bounds. The same argument works for weak derivatives by induction on this frame identity, starting from the genuine smooth core and the existing \(C^{100}\) transition. Every \(M_{j-1}\) bound has a representative on the actual cut by weak \(H^{j-1}\) compactness from nearby cuts and low-order continuity. Thus no unproved trace theorem for an \(S\) norm and no \(j\)-th derivative of the coordinate change are needed. At a regularized order the term \(\mathcal P_F(s_1)\) will be bounded separately by the new regularized \(G_j\), and (S15) is used only for the actual curvature. 

## 5. Rotational regularization at one unknown order

Use Lie rotations \(\Omega_i\) acting by the natural round rotations on angular tensors and spin sections (the spin weights here are integral). In particular all angular projections and all q-contractions are equivariant. Let \(\mathcal C=\sum_i\Omega_i^2\) and
\[
      J_h=(1-h^2\mathcal C)^{-1},\qquad
      T_I=J_h\Omega^I,\qquad 0<h<1 .
\]
The same notation denotes the equivariant action in each bundle, not a componentwise scalar inverse on an unrelated trivialization. This \(J_h\) is a smoothing operator, unrelated to the pair currents of (4). The Casimir commutes with every Lie rotation and every equivariant flat angular differential operator, including \(\nabla_q\) with the induced action on the added slot. Through any finite order the sums of the \(L^2\) norms of rotation words are equivalent to the usual round Sobolev norm. Indeed the rotations span each tangent space, with their frame action adding bounded zeroth-order terms; finite chart cutoffs and induction give both inequalities. The positive operator \(1-\mathcal C\) is uniformly elliptic on each fixed bundle. Its spectral powers give equivalent \(H^a\) norms at all integer orders and their duals, with
\[
 \|J_h\|_{H^a\to H^a}\le C_a,\qquad
 \|h^2J_h\|_{H^{a-2}\to H^a}\le C_a .
\]
Constants are independent of h. In particular \(J_h\to I\) strongly on every fixed Sobolev space.

For an angular bundle multiplier A one has
\[
 \begin{split}
 \|J_h(A f)\|_2&\le C\|A\|_{C^2}\|J_h f\|_2,\\
 \|[J_h,A]f\|_2&\le C\|A\|_{C^3}\|J_h f\|_{H^{-1}},\\
 \|J_h(A f)\|_{H^{-1}}&\le C\|A\|_{C^3}\|J_h f\|_{H^{-1}} .
 \end{split}                                                       \tag{S16}
\]
Indeed \([J_h,A]=h^2 J_h[\mathcal C,A]J_h\), and \([\mathcal C,A]\) consists of \(\mathcal C A\) multiplying the unknown and \(2\Omega_i A\) multiplying one rotation of it. For the first estimate use the \(H^{-2}\) norm of this expression on an \(L^2\) input, by one integration by parts; the second uses the \(H^{-2}\) norm on an \(H^{-1}\) input by duality, costing three derivatives of A. The last follows from the second and ordinary multiplication on \(H^{-1}\). In particular \(\|[J_h,A]\nabla_q f\|_2\le C\|A\|_{C^3}\|J_h f\|_2\). These formulas prove the needed relative bounds even on distributions at the inductive order. For any \(i\ge1\) one also has
\[
 \sum_{|I|\le i-1}\|T_I f\|_2
                 \le C_i\sum_{|I|\le i}\|T_I f\|_{H^{-1}},
                                                                  \tag{S17}
\]
by ellipticity of the rotations or their spectral norm equivalence. Each use is at fixed s. All statements hold for matrices, angular contractions and complex conjugation in the appropriate bundles.

To lift from \(j-1\) to j replace every angular norm of order j in (S1),(S2) by the sum of the corresponding \(T_I\) norms through j. Denote these by \(E_j^h,G_j^h\); the extra q-derivative in (S2) acts on the regularized variables with their natural connection. Similarly put
\[
       T_j^h=\sum_{|I|\le j}\|T_I\mathbf X\|_{L^2_s H^{-1}_\omega}.
\]
We first estimate low orders \(j\le12\) using the existing \(C^{20}_{\rm con}\) geometry bounds of GC-013a. For \(j>12\) suppose \(G_{j-1},E_{j-1}\) already known. All displayed regularized norms are finite for fixed h because the inverse gains two angular derivatives. In particular (S10) with \(j-1\) shows that \(\mathbf X\in L^2_s H^{j-2}\). Locally off the front the smoothed W entries are \(L^2_s H^1\), with s derivative in \(L^2_s L^2_\omega\). The smoothed frame and connection equations have the analogous ordinary lower regularity by (G2). Product identities below can equivalently be read as distributional first differentiations of the original equations followed by regularization. At fixed h these regularities justify the current identity by the \(H^1\) product rule on every truncated interval.

For any limit or endpoint in s one can identify a regularized trace from the low classical trace and the uniform \(H^{j-1}\) control of the regular geometry by weak compactness on the sphere. For curvature the \(H^{j-1}\) norm is only integrated in s. The specific trace argument for that case is in §8. There is no need to assume ordinary smoothness at an arbitrary angular order at the front.

**Product bookkeeping.** Put \(\mathfrak g=e+G_{j-1}\), which will be taken small, and \(\mathfrak w=E_{12}\) for \(j>12\). For derivatives of order \(\le j\) of a product, the terms with one factor of order j are bounded by the first line of (S16), with the other factor in \(C^2\). At an extra angular derivative on one factor the same rule applies through \(j+1\), treating \(\Omega^j\nabla_q F\) or \(\nabla_q\Omega^j F\) as the same equivariant operation. Terms with two new factors of order \(\ge j\) cannot occur here. If every factor has at most \(j-1\) derivatives, one controls it by the known ordinary norms. More explicitly put the largest derivative in \(L^2_\omega\), all others in \(L^\infty_\omega\) by two additional derivatives. Since \(\lfloor(j+1)/2\rfloor+2\le j-1\) for these j, this uses only known orders. For a product of geometry and curvature one can always put geometry in M and curvature in S: when the highest derivative is on geometry put the curvature in \(L^2_sL^\infty_\omega\) by the same argument. Two-pointwise-in-s products of singular geometry have at worst \(s^{-2d}\) and belong to S since \(4d<1\). At the borderline vertical term in (S8) a derivative of order \(j-1\) on X is new, and is controlled by (S17). It occurs only with a low factor of positive differential order on a small coefficient. When the derivative on X is \(\le j-2\), use (S10) at the known order, or at the low order for its \(C^2_\omega\) bound. None of these estimates places an angular supremum on the new highest-order factor.


## 6. The regularized radial and geometry estimates

For \(j>12\), write \(L_{j-1}=G_{j-1}+E_{j-1}\). The equations give
\[
 \begin{split}
     T_j^h &\le C_j\big(E_j^h+\mathfrak g E_{j-1}
                                        +\mathfrak w G_j^h\big),   \tag{S18}\\
     G_j^h &\le C_j\big(A_j+E_j^h+
       \mathfrak g L_{j-1}+(e+\mathfrak w)G_j^h\big).              \tag{S19}
 \end{split}
\]
All errors in (S18) contain a curvature factor. In particular the last two terms in (S18) are not replaced by \(\mathfrak g^2\).

For (S18) commute \(T_I\) with (S9). With all rotations on \(\mathbf X\) the \(M_1\) term has \(L^2_sH^{-1}\) bound \(Ce T_j^h\) by (S16). With one rotation on \(M_1\), use (S17) and the first line of (S16) to obtain \(C_j e T_j^h\). With two or more rotations on a coefficient and none of order j, the known \(\mathbf X\) bounds of (S10) give \(C_j \mathfrak g E_{j-1}\); with j on that coefficient use the regularized high coefficient, the low \(\mathbf X\) in \(L^2_s C^2\) and (S16) to obtain \(C_j\mathfrak w G_j^h\). On the right with all rotations on \(\nabla_q\mathbf W\), the \(H^{-1}\) norm costs only \(C E_j^h\) by (S16). A single rotation on its coefficient again leaves at most order j on \(\mathbf W\), and the remaining cases have the preceding lower and high-coefficient bounds. The algebraic \(M_3\) term is easier. The \(e T_j^h\) term is absorbed. In the low orders \(0\le j\le12\), ordinary (S8) at the known smooth lower orders gives \(\|\mathbf X\|_{L^2_s H^{j-1}}\lesssim E_j\) for \(j\ge1\). No estimate of an unsmoothed \(j\)-th derivative of \(\mathbf X\) is used at the induction step.

For (S19) set
\[
            K_j=A_j+E_j^h+\mathfrak g L_{j-1}
                                      +(e+\mathfrak w)G_j^h .
\]
We prove the bounds \(C_j K_j\) in the following order. The use of ordinary Gronwall in s is only for bounded background linear coefficients or the indicated integrable lower products on a fixed interval. The norms on each round sphere can first be taken after smoothing; no unknown ordinary high norm occurs.

1. **Trace and torsion.** Put \(n_*= -I/r\). The exact trace equation is
\[
      \partial_s(\tau+2/r)=2(\tau+2/r)/r-|n-n_*|^2 .
\]
Use \(T_I\) and then one additional equivariant angular derivative, \(|I|\le j\). When all \(j+1\) derivatives fall on a single n, the \(L^1_s L^2_\omega\) product is bounded by
\[
      C e\|s^{-d}\|_{L^2_s}
                     \sum_{|I|\le j} S(\nabla_q T_I n)
\]
by (S16) and the low \(C^2_\omega\) bound \(Ce s^{-d}\) on the other deviation. A term with j derivatives on one factor and one on the other uses \(M(s^d T_I\Delta n)\) against \(Ce s^{-2d}\) after weight removal. The remaining products use \(G_{j-1}^2\) and \(s^{-2d}\) in \(L^1_s\). The initial trace and its gradient are controlled by \(A_j\). Integrating with the bounded linear coefficient gives
\[
            M_j^h(\Delta\tau,\nabla_q\tau)\le C_j K_j .
                                                                  \tag{S20}
\]
In particular no angular derivative of \(W_0\) is demanded by this step. From (G2) the \(Nh_i\) equation has a \(W_1\) source and an n times h term. The flat n acts linearly on h and all other products have a small multiplier. The \(Nh_L\) equation has a \(W_2\) source and \(2|h|^2\). These are bounded in \(L^1_s L^2_\omega\) after regularization by the stated curvature norms and the product bounds. Thus both h entries have \(M_j^h\) bound \(C_jK_j\). Now
\[
       \partial_s c_i=-h_i-n_{ij}c_j,\qquad
       \partial_s a=-h_L+2h_i c_i,\qquad a(0)=c(0)=0.
\]
Integrate the flat n coefficient with its bounded integrating factor. All other terms have the required \(M_j^h\) bounds even before integration, since \(c=s(c/s)\) supplies a factor s to any \(s^{-d}\) loss. Dividing the integrated result by s is averaging. This gives \(M_j^h(c/s,a/s)\le C_jK_j\).

2. **Incoming divergence and one extra angular derivative of n.** Contract (G4) for n in the first and third angular slots. In the flat angular principal part this gives
\(r^{-1}(\operatorname{div}_q\widehat n-\frac12 d_q\tau)\).
The exact difference from that operator consists of contractions of \((E-r^{-1}I)\nabla_q n,\ p_{e_i}n,\ c_i Nn\). The connection action on an identity is zero. There are also the \(hn\) products and the curvature of index one in (G4). All expressions refer to contracted angular slots, so this statement follows also by writing the operators in a q-normal frame. Bound \(T_I\) of the principal error in S using (S16). With every derivative on n the factor is \(Ce S(\nabla_q T_I n)\). With every derivative on E the lower derivative \(\nabla_q n\) costs \(Ce s^{-d}\), integrable in \(L^2_s\). With one derivative on E the other factor is at most \(T_{\le j}n\) in S, and all other split terms use the known orders. The terms involving \(p_{e_i}\widehat n\) are bounded the same way without the derivative on n. The flat part of \(hn\) uses the already improved h. For \(c_i Nn\) substitute \(Nn=-n^2-R_{\cdot N\cdot N}\). The flat square gives a controlled \(c_i\), and every nonflat product involving n has at most \(s^{-2d}\) in S. In the extreme term write \(c_i W_0=s^{1-p}(c_i/s)\mathbf W_0\). The high curvature term now costs \(Ce E_j^h\), the high \(c/s\) term \(C\mathfrak w G_j^h\) by the low \(\mathbf W_0\) estimate in \(L^2_s C^2_\omega\), and the remaining splits \(C_j\mathfrak g E_{j-1}\). In particular the integrability at this step uses a mixed norm and not the logarithmically divergent square of the crude pointwise \(W_0\) bound.

Thus \(\operatorname{div}_q T_I\widehat n\) has S bound \(C_j K_j\), using (S20) and commutation with the round divergence. The identity \(2\|\operatorname{div}_q U\|_2^2=\|\nabla_q U\|_2^2+2\|U\|_2^2\) on trace-free symmetric tensors gives
\[
             S_j^h(\Delta n,\nabla_q n)\le C_j K_j .
\]
The same Riccati substitution now gives \(S_j^h(s^p N\Delta n)\le C_j K_j\). Choose a starting value averaged on a fixed interval compactly inside \((0,s_1)\), for example \([.09,.11]\). Integration of each regularized \(\Delta n\) from there gives a cost bounded by \(C_j K_j(1+(\int_s^{s_1}z^{-2p}dz)^{1/2})\) at smaller s, with a bounded cost at larger s. This proves
\[
           M_j^h(s^d\Delta n)+S_j^h(\nabla_q n)\le C_j K_j .
                                                                  \tag{S21}
\]
The starting value is never the unknown (possibly large) shear at zero.

3. **Remaining regular coefficients.** The equations \(NE=-n E,\ Nb=2h_i E_i\) give \(M_j^h(\Delta E,b)\le C_j K_j\) after subtraction of the flat solutions, by (S20),(S21), the front values and bounded-coefficient Gronwall. In (S6) the angular connection equations have \(W_1\) and \(W_2\) sources, and products \(n p_e,\ h p_e\); this gives the regular bound for \(p_e,p_L\). In \(N l_{ij}=R_{j L N i}-n_{ia}l_{aj}\) the curvature term has index two, the flat n coefficient is bounded and the flat l times \(\Delta n\) has already been controlled. Thus \(M_j^h(\Delta l)\le C_j K_j\). Finally \(N l_{Li}\) is a sum of an index-three curvature and \(2h_a l_{ai}\), with \(l_{Li}(0)=0\). Since
\[
       \int_0^s\|T_I W_3\|_2\,dz
           \le \left(\int_0^s z^{1/2}dz\right)^{1/2}
                           \|z^{-1/4} T_I W_3\|_{S}
           \le C s^{3/4} E_j^h ,
\]
and the product of the regular coefficients has \(M_j^h\) bound \(C_j K_j\), we obtain \(M_j^h(s^{-3/4} l_{Li})\le C_j K_j\).

4. **One extra angular derivative of l.** The symmetric trace-free equation is \(N\widehat l=-\operatorname{symtf}(nl)\). At the additional differentiated order its flat linear terms contain only \(\nabla_q T_I\widehat n,\nabla_q T_I\widehat l\), the former already bounded in S. The part with the derivative on the trace or skew part of l is multiplied by a deviation in n and costs at most \(Ce\|s^{-d}\|_2 S_j^h(\nabla_q l)\) in \(L^1_s L^2_\omega\). A term with the extra derivative on n likewise uses (S21). Lower terms obey the already stated product bounds. Integrate from the actual \(H^{j+1}\) trace of \(\widehat l\), using a bounded integrating factor, to obtain \(M_j^h(\nabla_q\widehat l)\le C_j K_j\).

Write \(l=\widehat l+(\theta/2)I+\upsilon J\) with J the oriented rotation. In the contraction of (G4) for l, after the \(\widehat l\) divergence, the principal scalar terms are the gradient of \(\theta/2\) and the rotated gradient of \(\upsilon\), up to signs. Their \(L^2\) cross term is zero by integration by parts on the sphere. They retain that orthogonality after equivariant regularization. The principal angular error \((E-r^{-1}I)\nabla_q l\) is estimated as in step 2; the high derivative there costs \(Ce S_j^h(\nabla_q l)\). The \(c_i Nl\) term uses (G2), with \(W_2,n l\) and the factor s on c. The remaining connection products are controlled by the preceding steps. The curvature in (G4) now has index three. The orthogonal gradient estimate therefore gives \(S_j^h(\nabla_q l)\le C_j K_j\), proving (S19). This calculation uses \(\widehat l\) for its symmetric trace-free part throughout; the skew scalar is recovered from the genuine nonintegrable equation.


## 7. The angular curvature equations and every unweighted source

For \(j>12\) put
\[
 \mathcal R_j^h=
     (e+F_j) E_j^h+\mathfrak g E_{j-1}
       +(\mathfrak w+F_j)(G_j^h+G_{j-1}).
                                                                  \tag{S22}
\]
The claimed first-order residual bound is \(C_j\mathcal R_j^h\) in S for the two rows of pairs one through three and in \(S(s^p\,\cdot)\) for the two rows of pair zero. The principal operators are those of the actual metric. Compare the algebraic right sides with their flat ones; equivalently move the commutator errors and deviations from the flat lower coefficients to the right when applying the divergence identity. On the left use \(T_I W_i,T_I W_{i+1}\), except for \(T_I(W_2-\mathcal P_F)\) in pair one. The derivative errors are estimated below with precisely these entries. Flat angular operators and the constant homogeneous scaling weights commute exactly with all \(T_I\). We use q-spin covariant derivatives so that flat spin terms are included in the flat angular operators.

**Derivative commutators.** The varying angular coefficients of the principal terms are \(b,E-r^{-1}I\); the varying D coefficients are \(a/s,c/s\). Each is small in the available low \(C^4\) norms and controlled by \(G_j^h\) after high regularization. For an angular term \(A\nabla_q W_i\), the piece with all rotations on the derivative gives the commutator \([J_h,A]\nabla_q\Omega^I W_i\), bounded by \(Ce\|T_I W_i\|_2\) on each sphere by (S16). One rotation on A uses the highest regularized W and the same small constant, through the first line of (S16). With all j on A use \(G_j^h\) against the pointwise-in-angle \(C^2\) lower \(\nabla_q W_i\) in weighted \(L^2_s\), bounded by \(C\mathfrak w\). Any other split has at most \(j-1\) derivatives on W and on A, and costs \(C_j\mathfrak g E_{j-1}\). The terms in pair zero involving \(W_0\) always retain \(s^p\). W entries in first angular terms in the unweighted pairs all have index at least one. For the corrected slot one may first commute with the genuine W and include the entire correction as below.

For a term \(A D W_i\) the all-on-D commutator is bounded by \(Ce\,\|T_I X_i\|_{H^{-1}}\) by (S16). With one rotation on A it uses \(\|T_{\le j-1}X_i\|_2\), which is bounded in the specified weighted S by \(C_j T_j^h\) by (S17). With j rotations on A use the low \(\mathbf X\) in \(L^2_s C^2_\omega\), bounded by \(C\mathfrak w\) by (S10). The remaining splits use \(C_j\mathfrak g E_{j-1}\), since X occurs with at most \(j-2\) derivatives there. Thus (S18) makes every such error \(O_j(\mathcal R_j^h)\). The coefficient \(-1\) of D from the scale derivative is constant. The N derivative is exactly \(\partial_s\) and contributes no commutator. This is the reason that one does not need an additional independent conormal derivative of the highest angular curvature.

**Algebraic products.** In the first rows the only potentially singular connection multiplying a curvature is \(B_m\) from \(T_{m,i+1}\), and it multiplies \(W_{i+2}\). In particular \(s^{-d}\) times this field is covered by \(\lambda_{i+2}\). In the second rows \(B_{\bar m}=\tau/2\) is regular. All other algebraic coefficients apart from the following two extreme cases are regular and bounded by the appropriate terms of \(G_j^h\) after subtraction of their flat parts. When \(W_0\) occurs in a pair-zero source its \(s^p\) factor is present. In the first row of pair one \(C_L W_0\) uses \(M_j^h(s^{-3/4}l_L)\) times \(s^{3/4-p}\mathbf W_0\), adequate also for the high coefficient by (S16). For the second row of that pair substitute (S7) **before commuting**. For the leftover write
\[
       (C_{\bar m}-C_F)W_0
           =s^{1-d-p}\big(s^{-(1-d)}(C_{\bar m}-C_F)\big)\mathbf W_0 .
\]
The first scalar power is \(s^{1/6}\). The middle factor has low \(C^3\) bound \(Ce\) and
\[
      M_j^h\big(s^{-(1-d)}(C_{\bar m}-C_F)\big)
                      \le C_j(G_j^h+\mathfrak g G_{j-1}).          \tag{S23}
\]
Indeed in the integral of (S7) the flat product is zero and all remaining products contain one n at most; in particular the integrand after regularization has \(s^d M\) bound \(C_j(G_j^h+\mathfrak g G_{j-1})\). Division of the integral by \(s^{1-d}\) is bounded. This proves the claimed source size for that term. More explicitly in all the displayed products, the highest curvature costs at most \(C_j e E_j^h\) by (S16). The highest regularized coefficient costs \(C_j\mathfrak w G_j^h\), and lower distributions of derivatives use \(C_j\mathfrak g E_{j-1}\). The low \(\mathbf W_0\) norm is \(L^2_s C^2_\omega\), not \(L^\infty_s\).

**Correction.** The following product bound is used both for the residual and for the algebraic discrepancy in the energy:
\[
 \begin{split}
 & S_j^h(s^{-1/4}\mathcal P_F,\nabla_q\mathcal P_F,D\mathcal P_F)
                   +M_j^h(s^d\mathcal P_F)\\
 &\hspace{35mm}\le C_j F_j(E_j^h+E_{j-1}+G_j^h+G_{j-1}).
 \end{split}                                                       \tag{S24}
\]
The first and last norms follow from \(2d+1/2<1\), (S16) and the fact that \(B_m\) uses only \(\widehat n\). The angular derivative on \(B_m\) uses the extra \(S_j^h(\nabla_q n)\) in (S21). The extra derivative on \(C_F\) is in \(F_j\), against the low \(s^{-d}\) bound of \(B_m\). Intermediate products with an additional derivative on one factor are estimated by the same rule as §5: the two highest-index possibilities use (S16), while the remaining splits use ordinary \(G_{j-1}\) or \(E_{j-1}\) and the actual \(H^{j+1}\) trace norm. The D estimate follows directly from the last equation in (S7) since \(s W_0=s^{1-p}\mathbf W_0\). A highest derivative of \(C_F\) multiplying \(sW_0\) costs \(C_j F_j\mathfrak w\), and the weighted curvature norm enters with the other highest derivative. The \(\tau\mathcal P_F\) product uses \(\Delta\tau\) in \(M_j^h\) and the regular background.

In the first row of pair one the correction is \(m\) applied to \(T_I\mathcal P_F\) when the genuine W equation is commuted first, hence (S24) and bounded \(E,c/s\) suffice. In its second row use (S7) first; \(N T_I\mathcal P_F\) cancels identically. The remaining product \(\tau\mathcal P_F\) and terms from writing right-side lower-order fields as corrected or uncorrected obey (S22), since \(\mathcal P_F\) may be substituted even when multiplied by a single \(s^{-d}\) coefficient, using \(4d<1\). The algebraic model cancellation for all pairs compares corrected and uncorrected entries via the first term in (S24). In particular no multiplication of a top angular derivative of \(W_0\) by an unweighted nonvanishing shear occurs.

The low ordinary orders \(1\le j\le12\) use the same calculation with \(T_I=\Omega^I\). All differentiated coefficients through \(j+3\) have the small low bounds e from GC-013. Every derivative error is controlled by \(C_j e E_j\) since at least one rotation hits a coefficient and the remaining radial derivative uses (S10). Terms with the correction cost \(C_j(e E_j+F_j e)\), by the known \(C_\omega^{j+2}\) bounds on the coefficient multiplying a high \(C_F\), or the low \(C_F\) bound times \(E_j\). Thus these residuals are \(O_j(e E_j+F_j e)\), without needing (S4) at higher front orders.

## 8. Fixed-h traces, flux, and induction

For \(j>12\), the true equations at the **known** order imply
\[
  \partial_s(W_2-\mathcal P_F,\ W_3,\ W_4)
                         \in L^2_s H^{j-2}_\omega .              \tag{S25}
\]
Indeed use the three second rows, with (S7) in the first of these rows. Angular derivatives of \(W_1,W_2,W_3\) through the needed total order \(j-1\) are in S. The vertical part is \((\bar c_m/s)X_i\), \(i\ge1\), in that space by (S10) at \(j-1\). The algebraic terms have exactly the weight gains explained in §7, in particular (S23) at the ordinary known order and \(s^{1/6}\mathbf W_0\) for the residual. The factor \(\tau\mathcal P_F\) costs \(s^{-d}\) in S. All products are in \(L^2_sH^{j-2}\) by the lower angular bounds. No trace is taken of the uncorrected \(W_2\) in this argument. Also \(W_2-\mathcal P_F,W_3,W_4\in S_{j-2}\). Hence these entries extend continuously in \(H^{j-2}\) to the front by one-dimensional Sobolev, and their values agree as distributions with the known low-order traces, including the equality between the old and new correction there. For fixed h, \(J_h\Omega^I:H^{j-2}\to L^2\) is bounded, even for \(|I|=j\). Their regularized boundary traces are therefore exactly \(T_I\) of the data in (S3), with L² norm bounded by \(C_j B_j\) **independently** of h. The same trace reasoning for the regular geometry is immediate from (G2), the traced equation and the integrable coefficient products through \(j-1\). In particular a regularized extra gradient of \(\tau,\widehat l\) uses at most the \(H^{j-1}\) trace before the operator of order \(j+1\) and the two-order gain. This justifies all initial values in §6. In the low orders the corresponding traces follow directly from GC-013a and (S7).

For each word use (S11) on a shell \(1\le v\le2,\ \eta\le s\le s_1\). The entries are homogeneously extended by their true scaling degrees. The v fluxes cancel by the same argument as in §3. At a constant-s cut, up to the fixed positive density and the common weights, the pair flux evaluated on ds is
\[
   \frac1v\left((a-s)|Y_i|^2+|Y'_{i+1}|^2
                     -2\Re(c_m\overline Y_i Y'_{i+1})\right),
                                                                  \tag{S26}
\]
where \(Y_i=T_I W_i\) and \(Y'_{i+1}\) is the actual second entry of the pair. Thus at the incoming lower cut the only nonvanishing limiting terms are bounded by \(C_j B_j^2\). To justify this, let \(F_h(s)\) be the integrated angular density of the squared norm in (S1) for the regularized fields. It is integrable for fixed h. Choose \(\eta\downarrow0\) with \(\eta F_h(\eta)\to0\). All first entries have a factor \(a-s=O(s)\), pair zero carrying its additional factor \(O(s^{4/3})\). The second entry of pair zero has the factor \(O(s^{4/3})\) on \(|Y_1|^2\), sufficient by this same sequence. Angular terms have \(c_m=O(s)\), and vanish by Cauchy–Schwarz and the regular traces just proved. The sequence may depend on h and is common to the finite set of words. A low-order flux uses the identical reasoning. At \(s=s_1\) the negative part and indeed the full absolute value of (S26) are bounded after integration by
\[
        C_j\{\mathcal E_0^2+ F_j^2(G_j^h+G_{j-1})^2\}
                                                                  \tag{S27}
\]
using (S15) and the \(M\) estimate in (S24) at this positive regular ratio. No boundary smallness of an unproved \(j\)-th frame derivative is used.

The signed calculation of §3 on this annulus, (S22) and Cauchy–Schwarz give
\[
 (E_j^h)^2\le
   C_j\big\{B_j^2+\mathcal E_0^2+
                F_j^2(G_j^h+G_{j-1})^2+
       e(E_j^h)^2+E_j^h\mathcal R_j^h+(\mathcal R_j^h)^2\big\}.
                                                                  \tag{S28}
\]
For clarity the model computation concerns all pairs of the same commuted spin field; rotations and \(J_h\) preserve those pair identities in the flat principal part. The derivative errors of the weights are those in UE-002 since the multipliers are independent of angle. Every term containing the difference of corrected and uncorrected entries in a model cancellation is bounded by \(C E_j^h S_j^h(s^{-1/4}\mathcal P_F)+C S_j^h(s^{-1/4}\mathcal P_F)^2\). This also proves equivalence to the full uncorrected curvature bulk up to the stated last term. Pair-zero sources carry \(s^{2p}\) in the current and cost \(S(s^p\cdot)\) on pairing. No derivative of a second angular rotation or of the regularizer is taken in s. The lower-order version with ordinary rotations uses the residual in the last paragraph of §7 and terminal correction \(C_j F_j e\).

It follows first from (S13) and these low-order versions that
\[
                   E_i\le C_i(B_i+F_i e),\qquad 1\le i\le12 ,
                                                                  \tag{S29}
\]
by absorption, using the available low geometry throughout. Thus \(\mathfrak w=E_{12}\le C(B_{12}+F_{12} e)\). Now (S18),(S19),(S28) yield after absorption
\[
 \begin{split}
 E_j^h&\le C_j\bigl(B_j+\mathcal E_0+\mathfrak g E_{j-1}
                     +(\mathfrak w+F_j)(G_j^h+G_{j-1})\bigr),\\
 G_j^h&\le C_j\bigl(A_j+E_j^h+\mathfrak g L_{j-1}\bigr).
 \end{split}                                                       \tag{S30}
\]
The coefficient \(C_j^2(\mathfrak w+F_j)\) of \(E_j^h\) upon substitution can be made less than \(1/2\). Thus both inequalities are uniform in h. Let \(h\downarrow0\). Weak compactness for S and weak-star compactness in \(L^\infty_s L^2_\omega\) for M, or monotone spectral convergence at almost every s, give exactly the unregularized estimates. Distributional identification of the limits follows from \(J_h\to I\) on smooth tests. Every step used only the preceding ordinary level for the finiteness of the regularized estimates.

Finally write \(D_*=e+A_K+B_K\). For the fixed finite sequence through K the bounds \(G_j+E_j\le C_j D_*\) follow inductively from (S30), choosing \(D_*\) small after the finite list of constants. In the first inequality one can then use (S13), (S29), the preceding estimate for \(E_{j-1}\) and \(B_{12}\le B_j\). This gives \(E_j\le C_j(B_j+F_K D_*)\) by induction, as claimed in (S5). In particular (S4) gives the quantitative low-to-penultimate estimate \(E_{K-1}=O_{K,*}(\epsilon)\). A possible \(O(d_*)\) component in high geometry due to the angular cut is harmless. The proof used no signed higher-order estimate like (SD3) beyond the original low orders, no regularity of the exterior above that budget, and no high-order limit of \(\widehat n\) on the rough face. \(\square\)


## 9. Trace sizes for the GC-027 input ball

Here \(d_{\rm ball}\) denotes the radius in that note, distinct from the exponent d above. Take K to be its fixed large integer. Given (2),(3),(6),(7) and the stated normalized ball of GC-027a, one has
\[
 \begin{split}
 \|\varphi\|_{H^{K+2}}+\|C-2\|_{H^{K+1}}+
           \|\eta\|_{H^{K+1}}&\le C_K(d_{\rm ball}+\epsilon),\\
 \|B\|_{H^{K+2}}+\|\eta\|_{H^K}
       +\|\eta_{\rm az}\|_{H^{K+1}}&\le C_K\epsilon,\\
 \|D\|_{H^{K+1}}+|\kappa|+\|C-2K_{g_0}\|_{H^{K-1}}
                      &\le C_K\epsilon^2 .
 \end{split}
\]
Constants here may also depend on the fixed cutoff and ball shape. In the preceding notation \(g_0=e^{2\varphi}q\). At \(v=1\) the canonical frame is \(E_i=e^{-\varphi}\mathring e_i\), the shift is \(-B\), \(h_L=-2\kappa,\ h_i=-\eta(E_i),\ \tau=-C\). Also
\[
       l=(1-D/2)I-\tfrac12 S_qB,\qquad
                  \widehat l=-\tfrac12 S_qB
\]
in the unit round identification, by \(S_{g_0}B=e^{2\varphi}S_q B\). The angular screen connection difference uses one derivative of \(\varphi\); the L spin is determined by the skew bracket of (H5), and involves at most one derivative of E and B together. Thus \(A_K\le C_K(d_{\rm ball}+\epsilon)\), \(F_K\le C_K\epsilon\). The torsion trace itself has the additional \(H^{K+1}\) bound used separately by MS-7.

For the corrected middle curvature the trace formula is
\[
 W_2-\mathcal P=-K_{g_0}+\tfrac14(2-D)C+
                                i\,\operatorname{curl}_{g_0}(-\eta).
\]
Its real part is \(O(\epsilon^2)\) through \(H^{K-1}\) by the last displayed input and is \(O(d_{\rm ball}+\epsilon)\) in \(H^K\). Its imaginary part is \(O(\epsilon)\) even in \(H^K\): the invariant meridional one-form is closed, and the azimuthal part has \(H^{K+1}\) size \(O(\epsilon)\). At \(W_3\) use (G4), with \(\widehat l\) and \(D\) differentiated once, h in \(H^K\), and the connection acting trivially on the identity. At \(W_4\) use outgoing Riccati and \(L_0=\partial_v-B/v\). In the homogeneous unit normalization the derivative of \(l/v\) contributes \(-l\), its drift involves \(B\nabla l\), and its spin acts trivially on the identity, so the flat terms cancel and all remaining terms are \(O(\epsilon)\) in \(H^K\). This proves \(B_{K-1}\le C_K\epsilon,\ B_K\le C_K(d_{\rm ball}+\epsilon)\). These computations use angular differentiation of the actual **front formulas**, which are identities of the already identified low-order traces as functions. They use no order K derivatives of the exterior, and (S25) identifies the appropriate traces of the angularly regularized interior against those functions.

Consequently (S5) gives \(E_{K-1}=O_K(\epsilon)\) and \(G_K+E_K=o_{d_{\rm ball}\to0}(1)\) when the low background bound e has that same smallness and the amplitude is taken sufficiently small after the ball radius is fixed. The independent expansion \(C\) may stay a fixed small distance from 2 in its highest norm while \(\epsilon\to0\). No uniform bound for the limiting transverse shear at \(s=0\) is used to deduce these statements.

