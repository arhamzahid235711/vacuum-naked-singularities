# UE-012. The actual late restart and smooth persistence

Agent 1, independent review, 2026-12-27. Scope is the primary fixed prescription (F), MS-5a–d and the handoff to K in the manuscript identified by the author as 1e077bc. I used the working copies in ../final-restart, SHA256 5228f85f2cc29f35fa0aab37b95700476f2dce5406b06a5fae07c5142d9fb993 for body.tex. I checked Jonathan Luk, arXiv:1107.0898, §§2.1–2.5 and 3, including Definitions 1–2, Theorems 1–2, 5 and the orientation statement after Theorem 2, using ../refs/arxiv/1107.0898.pdf and its text extraction. This uses the stated smooth local theorem as an input.

## 1. Quantifiers for existence

Let \(X_*\le1\) be a supremum of compatible compactified optical domains. Take one fixed smooth repair. Keep its old open overlap and its entire prescribed smooth outgoing data (F). The estimates already established uniformly in the filling are the lower conormal estimates through order 24, their indicated low suprema, the ordinary bounds on the outer collar and the regular band, and the strict chart margins. The ordinary smooth derivatives near \(u=0\) below can depend on this repair.

* For \(X_*=1\), smooth one-sided control of the compactified metric and d is the desired endpoint assertion. No physical characteristic existence theorem is applied at \(x=1\).
* For \(X_*<1\), the all-order argument gives an actual smooth limiting face **at** \(X_*\). Restart just once at that face. The width, optical inverse neighborhood and smooth norms in the new solution can all depend on the fixed repair and \(X_*\). They only have to be positive or finite there.
* At fixed repair on a range \(X\le X_*<1\), canonical initial norm bounds in Luk can be taken uniformly, because all clock factors and enough derivatives are bounded on a compact physical range. Theorem 2 explicitly includes canonical uniqueness over the long face and states that the opposite orientation has the same conclusion. Theorem 5 is in the corner construction. Neither statement alone gives the required coordinate comparison for a different optical gauge. The proof below uses only the inverse function theorem on one smooth new strip. Theorem 5 by itself also does not equate a new solution with a mere limit of initial data. The comparison is by matching all jets at that face.
* A physical strip width uniform as \(X\to1\) does not follow from the cited bound. Even the exact flat model in the manuscript clocks has physical \(\gamma=(v_X+b_0)^2 q\) at the sphere, making the chart determinant in \(G_0\) grow like \(v_X^4\). Rescaling the metric by \(\Omega_X^2\) while keeping s normalized on \([0,1]\) would require paired outgoing affine clock \(\Omega_X^2 r\), giving flat outgoing expansion \(2/(D\Omega_X^2(v_X+b_0))\). That diverges too. These observations concern the applicability of the norm estimate, and do not rule out other continuation estimates. No such additional uniformity is required for (F).

## 2. Data along C and their ordinary normal derivatives

Write \(N=\partial_y\) in the C-adapted, unshifted gauge. On \(C=\{y=-b_0\}\) one has \(a=b=c=0,\ L=\partial_x\), and \(e_i\) is tangent to the x cuts. Use the compactified metric and the curvature d. The physical angular label map through (S0) depends only on v and the old angles. The further change of origin cancels exactly in u. In particular the C-frame quantities on the corner are ordinary regular fields with the stated order-80 reserve. The order-30 conormal measurement through the rough front would alone be insufficient for the highest regular angular corner values in the next count.

On C itself \(W_4\) uses two derivatives of the cut metric and the prescribed nonaffinity via (GC-012). Beyond \(v_b\) the outgoing shear is zero and the clock is affine, so \(W_4=0,\ \mu=0\) there. The apparent divisions by \(\Omega\) occur only on a fixed compact part. The linear generator hierarchy uses one more derivative to reach \(W_3,s\), one to reach \(W_2,T\), one to reach \(W_1\), and one to reach \(W_0\). Thus \(L_0=74\) common tangential orders are available with smallness. Every finite order is available with a repair-dependent bound. The angular connection and the L rotation on the cuts use only the cut metric and its chosen frame. No derivative transverse to C occurs in this step.

Let F collect the unshifted frame, connection and Schouten components. Suppose the jets of F and W of order \(N^a\) on C for \(a<j\) have tangential orders through \(L_0-2a\). Use a nonnegative target budget \(L_0-2j\). Then
\[
 \begin{array}{c|c|l}
 \text{quantity}&\text{available tangential order}&\text{source}\\ \hline
 N^j F&L_0-2j+2&(S1),(G2)\text{ at }j-1\\
 N^j W_1,\ldots,N^j W_4&L_0-2j+1&\text{second rows at }j-1\\
 N^j W_0&L_0-2j&\text{first row at }j .
 \end{array}
\]
Indeed \(N^{j-1}mW_h\) has no \(cN^jW_h\) term on C, and the remaining largest derivative is angular on \(N^{j-1}W_h\). On the first row, write \(L=\partial_x+b^A\partial_A+aN\) before applying \(N^j\). At C the leading transport is \(\partial_xN^jW_0\). The only self-commutator at order j is \(j(Na)N^j W_0\). The \(b\) commutator has at most \(j-1\) normal slots. The new derivative on \(N^jW_1\) costs one angular slot. A linear ODE on C from its initial corner gives the indicated budget by angular differentiation, then recovery of mixed x derivatives from that equation. In particular the initial \(N^jW_0\) value there needs at most \(j+(74-2j)=74-j\) ordinary derivatives, supplied on the regular old corner. The count \(74-2j\ge30-j\) holds throughout \(j\le30\). For individual control through arbitrary ordinary order m use \(L_0=2m\), enlarging the smooth tangential reserve on (F) and the regular corner accordingly for the fixed repair.

## 3. Ordinary persistence without a moving-interface loss

Write \(p=y+b_0\) for the unshifted radial depth here and \(\mathcal D_X=\{-\rho\le x\le X,\ 0\le p\le D(x,\omega)\}\), \(D=U+f+b_0\), adjoining the old interval for Sobolev estimates. The known strict margins place D between two fixed positive constants with bounded first derivatives. Use \(0\le x\le X\) for the energy calculation with lower face \(x=0\). The upper graph is spacelike as checked in the manuscript. The time differential \(d(x+p)\) is uniformly timelike. All norms or constants in this section may depend on the fixed repair and the derivative order.

The low base uses \(W_0\) transport with the co-normal fields, the integrable \(w^{-1/3}\) bound, the \(NT\) equation, then the \(NW_1\) equation and one more \(LW_0\) estimate as in the manuscript. The remaining terms on the first row contain no singular coefficient on \(W_0\) itself. The corrected pair originally controls \(W_2-\mathcal P\), and the correction becomes unweighted after T has become bounded. Ordinary normal derivatives are obtained first for the geometry, then for \(W_1,\ldots,W_4\), then for \(W_0\). Commute N through the actual L and m before using the conormal representation. The last step again has \(j(Na)N^jW_0\) and a first conormal derivative of \(N^jW_1\), leaving \(13-3-2j\) additional conormal slots for \(0\le j\le4\). This suffices for all ordinary derivatives through four. Undoing tilt and translation requires through five derivatives of f and z, below the \(H^{25}\) reserve on the three-dimensional label domain.

For \(j\ge5\) suppose ordinary \(H^{j-1}\) control holds uniformly in X. In differentiated products at most one factor may exceed order \(\lfloor(j+1)/2\rfloor\), and the maximum order after separating the commuted principal curvature derivatives is j. For \(j\le8\) the lower factors have ordinary suprema from the preceding base. At \(j\ge9\) the lower count is at most \(j-4\). On a uniformly Lipschitz graph three spare derivatives give the suprema by \(W^{1,2}\to L^4,\ W^{1,4}\to L^8,\ W^{1,8}\to L^\infty\) in dimension four. Apply these first-order inequalities separately to scalar coordinate derivatives in original coordinates, using the bi-Lipschitz flattening \(p=\sigma D\) only for each first-order inequality. The positive old length and the upper bound on X give uniform constants. This avoids differentiating D more than once.

With \(Q^{[j]}\) denoting the arrays of ordinary derivatives of Q through order j, the radial ODEs satisfy
\[
 |\partial_p F^{[j]}|\le C_j(1+|F^{[j]}|+|W^{[j]}|).
\]
Integrate the inequality for \(e^{-Mp/2}F^{[j]}\) on a single ray beginning at C. The extra term has favorable sign. The upper endpoint D is merely a bound on the length. Gronwall and Cauchy–Schwarz give
\[
 \sup_{0\le p\le D}e^{-Mp}|F^{[j]}|^2
 \le C_j\left(1+\int_0^D e^{-Mp}|W^{[j]}|^2\,dp\right),
\]
independently of \(M\ge1\). This is a raywise estimate before taking any angular integral. Define
\[
 E_j=\int e^{-M(x+p)}|W^{[j]}|^2,\qquad
 F_j=\int e^{-M(x+p)}|F^{[j]}|^2
\]
over the slab \(0\le x\le X\). It follows that \(F_j\le C_j(1+E_j)\). In the ordinary first-order Bianchi currents the principal commutator has the schematic form \(\partial^\beta F\,\partial^{\alpha-\beta}\partial W\) for \(1\le|\beta|\le|\alpha|\le j\). Thus the commuted source at each point is bounded by \(C_j(1+|W^{[j]}|+|F^{[j]}|)\). Divergence errors from the frame and partitions are of lower or equal order. The paired current contracted with \(d(x+p)\) is positive definite on the differentiated fields. One can see this from its two squared terms with coefficients \(1+a,1\) and mixed term with coefficient c in the unshifted chart. Dropping the two nonnegative terminal fluxes therefore gives
\[
 c M E_j \le C_j+C_j(E_j+F_j).
\]
The initial fluxes are finite by the old smooth overlap and the jet hierarchy above. The weight is at most one on both lower faces. Choose \(M=M_j\) large after fixing the constants from the lower induction. This proves both bounds uniformly in X, since the reciprocal weight is bounded by \(e^{M_j(1+\sup D)}\) on this fixed slab. The induction closes.

For an explicit check at every angular maximum and minimum of the last graph, take a scalar ordinary derivative \(Q_\alpha\) of any F or W component. Pull back that **single derivative** by \(p=\sigma D(x,\omega)\), \(0\le\sigma\le1\). Its Lipschitz norm on the product is bounded by
\[
 C(\|Q_\alpha\|_\infty+\|\partial Q_\alpha\|_\infty),
\]
using only \(D,\partial D\), and the right side is finite by \(H^{|\alpha|+4}\) with the first-order embeddings. Each jet extends continuously to the terminal product, including angular extrema. The front \(u=0\) stays a fixed positive distance from the upper and lower edges since \(U\ge.15\) and \(b_0+f>.8\). Thus the unshifted metric is smooth up to the terminal time on an open band containing the front in those coordinates. The null geodesic equation with x parameter, differentiated successively in labels on that fixed band, and the inverse angular flow bound give all derivatives of f, then of z by tangency. D is now smooth. Applying the chain rule to the original fields on the smooth product gives a genuine smooth closure, with no differentiation of a maximum over angularly varying radial domains.

## 4. Physical restart at a terminal \(X_*<1\)

Use \(X=X_*\) and \(D=D(X,\omega)\), now smooth, positive and bounded above. The unphysical smooth limits give physical smooth limits there since \(\Omega_X=1-X>0\). The genuine incoming cut metric and shapes along \(x=X\) obey the constraints by continuity. On C take a short further segment of the already fixed smooth data (F). With \(v_X=(1-X)^{-1}\) use
\[
 s=(y+b_0)/D,\qquad
 r=D(\lambda^\sharp-\lambda_X^\sharp)/(\partial_v\lambda^\sharp)_X .
\]
Choose a compact common positive r length by monotonicity and smoothness of the clock and compactness of the sphere. Along each generator these clocks are affine. At the corner \(\partial_s=DN,\ \partial_r=D^{-1}\partial_v\), with physical pairing \(-2\). The angular derivative of a change of cut adds only a null generator to the corresponding tangent, so the induced cut metric is positive in either clock. The two Raychaudhuri constraints in these clocks follow respectively from smooth limits and the prescribed marked area equation. Set the initial torsion to its boosted value \(h+d\log D\) in physical units. The two clock functions vanish at the intersection on their respective faces, so the sphere tangents there agree. This is regular characteristic data in Luk's Definitions 1 and 2, including the equations defining the two affine second fundamental forms, and uses no prescribed independent transverse information on the further outgoing segment.

A useful direct check of the norm hypotheses, including quantities on a new outer face where no spacetime has yet been constructed, follows. It suffices to have the two canonical sphere metric families through \(C^8\) and corner torsion through \(C^6\), with finite face lengths and uniform metric nondegeneracy on those faces. This is a sufficient smooth count here. No claim about minimal regularity is involved.

* On an outgoing affine face use L for the generator, N for its paired null normal, e tangent to the cuts and \(h_i=-g(\nabla_iN,L)/2\). The outgoing shape l and screen connection require one metric derivative. The equation
\(\mathcal D_Lh_i=-2l_{ij}h_j-\tfrac12 R_{LNLi}\)
is linear after replacing the curvature component by the outgoing cut Codazzi equation. This gives h with a cost of two derivatives of the metric. The identities \(\eta=-\bar\eta=\zeta\) hold in canonical unit lapse along a face in Luk's conventions.
* The transverse shape satisfies
\[
 \mathcal D_Ln_{ij}=R_{jN L i}-2\mathcal D_i h_j
                    -l_{ik}n_{kj}+2h_i h_j .
\]
For this identity use \(\nabla_LN=-2h_ke_k,\ \nabla_L e_j=-h_j L+P_{Ljk}e_k\) and \([L,e_i]=(P_{Lik}-l_{ik})e_k\) in the curvature commutator. The mixed curvature is a linear combination of the two parts of \(W_2\) fixed by the Gauss and normal curvature identities, hence linear in n for given l and h. This is a linear transport with known initial value from the other face. It costs three derivatives of the metric. The transverse lapse derivative follows from Luk (5) with known \(\rho,\eta,\bar\eta\), the generator lapse derivative zero and corner value zero.
* The outgoing extreme \(W_4\) follows from the shear equation and \(W_3\) from Codazzi. \(W_1\) follows by applying the cut Codazzi equation to n, costing four total metric derivatives. Transport \(W_0\) along L by its first Bianchi row with one angular derivative of \(W_1\). This row involves only L and cut derivatives and the already determined connections in those directions. The value of \(W_0\) at the sphere comes from the incoming shear equation. Five metric derivatives suffice before subsequent angular differentiations. Throughout these steps at most three derivatives beyond the metric-originating count are needed for the angular flux and sphere norms. The torsion uses at most six angular derivatives, including those in the transverse shape, Codazzi and the final Bianchi transport.
* Reverse the roles of the two generators on the incoming affine face, with the corresponding sign of torsion. This supplies both sides of Luk's \(G_0,O_0,R_0\) in a finite fixed angular atlas. On \(X\le X_*<1\) the uniform-in-X values follow from the all-order bounds on the fixed repair, the smooth D and a compact extension of the prescribed C profile in the physical v variable. For example take the further C segment inside \(v\le(1-(1+X_*)/2)^{-1}\). The positive r length can be chosen commonly on this truncated range by the same clock inequalities.

The long initial face has length one in s. Apply Luk Theorem 2 in that orientation, using the explicit orientation conclusion after its displayed estimates. The smooth new solution lies in \(0\le s\le1\), \(0\le r\le\delta\) for some positive \(\delta\). The proof needs only this one value. To recover v launch incoming affine normals to the original v cuts of C with the same normalization and angle labels. Along \(x=X\) these coincide with the old ones. Their angular Gram matrix is the prescribed positive cut metric. The equality \(g(N,\partial_v)=-2\) propagates along the incoming affine rays by geodesic variation. Together these facts give full rank. Compactness and local inversion give the comparison chart for this fixed smooth solution. As in UE-011, \(dr=D\Omega_X^{-2}dx\) on the initial face, and with \(q=(1-s)\partial_\omega f\),
\[
 D ds=du+q_A d\omega^A+(-a-b^Aq_A+|c+Eq|^2)\,dx .
\]
At the top the derivative of s along the desired moving edge is \((-.04-a+|c|^2)/D<-.02/D\), and \(\partial_u s=1/D>0\) on the incoming face. The lower edge is \(s=0\) on C. Consequently the entire desired short advance stays inside the supplied strip by the strict margins, even for angular D. The open inverse tests may use a coordinate-only extension across the edge and then restrict to the genuine characteristic solution.

## 5. Exact base of the jet comparison

The shortest useful addition to the manuscript is to explain why the initial values for the C hierarchy at this **new** corner agree. The hierarchy itself propagates these values and does not prescribe them. At the sphere undo the canonical reciprocal boost in physical cut frames. Then the two affine shapes and the torsion coincide with their old values. The first derivatives along the generators of their respective shapes also coincide by the smooth prescribed face metrics. The shear equations on the two initial faces therefore determine matching \(W_0,W_4\). The two cut Codazzi equations determine matching \(W_1,W_3\). The remaining two real components of \(W_2\) follow from the Gauss and normal curvature equations
\[
 W_2-C_{\bar m}B_m=-K-\tfrac14\operatorname{tr}n\operatorname{tr}l
                           +i(dh)(e_1,e_2),
\]
in the physical cut conventions of GC-011f (12). All angular derivatives of these values also agree on the full sphere. Transform using (S0a) with \(\Omega_X>0\). The Schouten fields at this sphere are fixed by the incoming shape, torsion and prescribed nonaffinity. The C screen and its rotations are fixed by the cut metric and the bracket with L, and \(l_{Li}=0\) there. This supplies the common initial values of every field needed in the C hierarchy.

The linear C hierarchy now identifies all tangential jets at the sphere, including the x jets, by smooth ODE uniqueness with the same smooth driving data across x=X. To match the entire incoming face at zeroth x order, the equation for E with n expressed using the intrinsic angular metric has the same initial value and coefficients. It fixes n in the parallel screen and, by its normal derivative, \(W_0\). Then the successive radial systems for \(W_1,s_i,c,P_e\), \(W_2,l\), then \(\mu,P_L,a,b\) and \(W_3,W_4,l_L\) are exactly those at the end of MS-5d. At each subsequent x order the first Bianchi rows determine the derivatives of the first four entries, the geometry uses only these entries, and the last second row determines \(W_4\). Commutation is done in the unshifted C frame. Thus all mixed jets match. The old and new solutions glue smoothly. The front and the bootstrap continue by the same null geodesic prescription and strict improved margins. A last \(X_*<1\) is excluded.

**Conclusion.** The stated fixed-(F) argument needs no additional uniform quantitative characteristic existence theorem. The strongest potential objection, an inference of a uniform physical advance up to \(X=1\) from Luk's size parameters, would be unjustified and is unnecessary. The angular-extremum regularity argument and the base calculation at the new corner above fill in two steps worth spelling out. The uniform band bounds then give the same regular input at K as in UE-011, without any change in the claimed \(p<6\) topology.
