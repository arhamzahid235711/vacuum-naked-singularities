# UE-014. A homogeneous interior from exterior data, the genuine vertex cone and its spatial section

Here we construct the positive affine-depth side of the reversed evolution. Only after the cut test in GC-027 do the old optical sheets become the true marked cones. The low regularity estimates in this argument precede the stationary lift.

## A. Inputs and assertion

Choose first the finite derivative hierarchy. For definiteness take the manuscript's \(k=300\), tangential order 106 for coordinate Christoffels, and \(J\ge600\) usable regular input orders. Constants can depend on the fixed shape parameters, the annular ratios, collars and orders. Write e for a sufficiently small upper bound for scaled deviations from the flat model, possibly a small power of the corner amplitude \(\epsilon\).

1. Take a classical vacuum exterior in old labels
\[
 g=-4\Omega^2\,dU\,dV_R+\gamma_{AB}(d\omega^A-b_R^A\,dU)(d\omega^B-b_R^B\,dU),
 \qquad U<0,\quad V_R>0 .
\]
Use GC-010, GC-016e and GC-018 on bounded ratios through a two-sided neighborhood of \(\Sigma_0=\{U+V_R=0\}\), including their characteristic data and the affine estimates on the exterior side of GC-011. Retain the whole punctured spatial ball of Cartesian radius 96, with margin. As in UE-004 this is obtained by fixing \(a_0\) small, \(48a_0^2<a_0\) with strict margin, and making the preliminary dilation by \(a_0^{-2}\). Only a bounded ratio just greater than 1 is needed here. In the reversed orientation let
\[
 \begin{split}
 v&=-U,\qquad N=-2\nabla v=-\Omega^{-2}\partial_{V_R}=\partial_u,\\
 u&=-\int_0^{V_R}\Omega^2(-v,z,\omega)\,dz,\qquad y=u+f,\qquad
 f=-v+\int_0^v\Omega^2(-v,z,\omega)\,dz .
 \end{split}                                                     \tag{H1}
\]
Thus \(y=-v\) on \(\Sigma_0\). On the front \(u=0\), in the transported angles, the limiting angular metric and null tangent with \(Lv=1\) are
\[
             \gamma_0=v^2 g_0,\qquad L_0=\partial_v-v^{-1}B^A\partial_A .
                                                                  \tag{H2}
\]
These are the homogeneous metric and shift of the exterior data. The affine correction has zero tangential trace and the shift sign is reversed because \(v=-U\). In particular the facts that \(f\) need not be homogeneous and that \(g\) on the **open exterior** need not be homogeneous do not affect (H2).
2. Use the homogeneous constraint equations (2) of GC-027 and the small estimates there for the input ball. The comparison before the fixed point uses only (H2), those small bounds, and the exterior and repair estimates. The nonflat-cell calculation is made **at** the fixed point, where \(g_0-q,B=O_\gamma(\epsilon)\), \(D,P_0=O_\gamma(\epsilon^2)\) and \(|S_q B|=\sqrt2\,\epsilon+O_\gamma(\epsilon^2)\) on the plateau by MS-7e and GC-027h. Here \(D=\operatorname{div}_{g_0}B,\ P_0=\kappa/2\).
3. Use the small punctured spatial data and both smooth repaired evolutions of UE-001–003, with \(V_b=3,L=24\), including the shell estimates and regular chart margins. Use GC-013 for compactness and interface estimates, GC-014a for identification of the open exterior and graph, and GC-014b,c, namely (U2)–(U9), for interior comparison. Below we check all the comparison hypotheses for two limits and for a dilation, including the chart, front and tube identifications. These inputs require no previously constructed reference cap. In particular the first use of compactness here stops before the old argument comparing to an SR reference.
4. Denote by (H+) the \(C^{1,\sigma}\) regularity and transverse derivative conclusions of MS-6c in the actual affine band. They hold by that argument on each input of the ball, with constants allowed to depend on the individual nonzero twist. The low comparison and compactness use only the uniform weaker bounds.

**Assertion.** The limiting open interior \(u>0\), completed by its regular timelike chart, is uniquely determined in the stated small class by (H2). It has an exact dilation action and a regular timelike orbit with a homogeneous orthonormal marking. It contains a nonflat regular cell in the twisted case. In particular it can be constructed without importing the SR regular-axis theorem. The resulting metric can be fixed before the choice of the approximating sequence for the marked instability assertion. On the whole retained earlier portion there is a family of complete emitted null cones from that orbit through the punctured spatial section, with no cut or conjugate point up to a fixed relative collar beyond that section. Here complete through the section means that every direction is covered up to and a little beyond the section. The distinguished cone corresponds to the orbit point with reversed time 2. On the front it has a graph \(v=v_*(\omega)=1+O(e)\), in general nonconstant, and a separately varying normalized affine value. The true repaired cones converge to this actual sheet in the sense of UE-005 and meet all the overlap and regularity requirements of (F) and UE-006. Under (H+) after the cut test of GC-027b,e the identified rays supply the past-side hypotheses for MS-R1–3. On the polar annulus the old incoming label in the reversed problem is \(v^-=-U\). Its temporal extension \(V^-\) in the central charts need not agree with that optical function there.

## B. Extracting the cap and proving homogeneous front data

Take any family of smooth spatial repairs. Use the past part only for now. In (H1) the exterior occupied by the limit is \(u<0\), while the positive side is the proposed cap. The bounds and compactness of UE-004 and GC-013 give a subsequence in the common polar and central charts, with classical \(C^{120}\) convergence on compact positive-scale subregions off \(u=0\), and the regular overlaps and transition maps there. The upper reach can be taken strictly greater than \(2.9\), using the provided reach 3. Use a diagonal exhaustion at all positive scales. At the front use the common trace argument of GC-013. In scaled variables with \(w=|u|/v\), the transverse derivatives of the following list, with at least 108 tangential derivatives, are bounded by \(C(1+e w^{-1/3})\),
\[
 {\cal T}=(E,b,c,a,h_i,h_L,P_{Xij},l_{ij},l_{Li},
       \operatorname{tr}n,\ W_2-\mathcal P,\ W_3,W_4).           \tag{H3}
\]
Integrating from \(-\eta\) to \(+\eta\) before removing the smoothing gives an \(O(\eta^{2/3})\) error on every fixed scaled shell. Thus the two limiting traces agree including tangential derivatives. No \(\widehat n,W_0,W_1\) trace occurs. GC-014a applies to the exterior because both its spatial data and optical normalization are fixed on every punctured annulus, the limiting collar is ordinary and the power estimate for \(u<0\) keeps past curves away from the missing centre and front in reversed time. It identifies the open negative side, the entire graph \(f\), and the exterior marking with (H1), including at every comparison scale. Therefore (H2) holds on the positive boundary of every such limit.

**Canonical screen.** The tilted frame is parallel along \(N\), \(c_i=a=0\) at \(u=0\), and \(g(L,N)=-2\), \(Lv=1\). At the boundary these conditions force \(L=L_0\) and the screen is tangent to the actual cuts. In an oriented local q-orthonormal frame \(\mathring e_i\) choose the boundary angular vectors
\[
     E_i^*=\frac1v(q^{-1}g_0)^{-1/2}\mathring e_i.                \tag{H4}
\]
The notation for the positive endomorphism is with q on the tangent space. It is the same bundle map on overlaps. Rotate the existing frame by the unique screen rotation \(R(v,\omega)\) taking its boundary value to (H4) and extend R constantly in u. Because the boundary frames and their scaled derivatives are \(O(e)\) from the same flat polar frames, \(R-I=O(e)\) with the available tangential derivatives. The transformation respects the fixed q transitions. In computing connections one must include \(X(R)\) in the skew screen connection. This costs one available tangential derivative and \(O(e)\) in shell units, since \(NR=0\). Tensors and mixed bounds used by GC-014b,c are preserved. The combinations \(E_i^*, \mathring e_i \omega_k\) used in the Cartesian tube tetrad remain globally defined. The initial tilt \(z_i\) of (G7) need not scale, and the angle between the original parallel frame and (H4) can depend on v. These auxiliary choices disappear from (H3) after the canonical rotation. There is no free null rotation on the front, since adding a nonzero multiple of N to a screen tangent changes its u derivative. The old graph f is absent from the interior equations in \((u,v,\omega)\).

**Why the entire list is homogeneous.** Here is a direct verification, also proving that agreement of the leading metric and shift suffices. Put \(\theta=\operatorname{tr}l,\ \tau_n=\operatorname{tr}n,\ \kappa=-h_L\). At the front \(\gamma=\gamma_0\). On each side rotate at fixed u to the genuine cut by
\[
           \tilde e_i=e_i-c_iN,\qquad
           \tilde L=L-2c_i e_i+|c|^2N .
\]
The difference of angular screen connections and of h from their cut versions is \(O(w^{5/6})\), and the change of l is \(O(w)\). This uses \(c_i=O(w)\), \(\partial_\omega c_i=O(w)\), \(|n|=O(1+e w^{-1/6})\), and (G1). Thus l is symmetric in the limit, and \(P_{e_i}\) is the Levi-Civita spin connection of the boundary angular frame. The angular bracket gives
\[
      L_0 E_i^A-E_i^B\partial_B b^A=(P_{Lij}-l_{ij})E_j^A .
\]
The terms \(aNE_i^A,c_iNb^A\) vanish in the limit by (G2). Hence the skew and symmetric parts determine \(P_L,l\). In angular tensor form \(l=\frac12\mathcal L_{L_0}\gamma_0\), whence
\[
     v\,l_{\rm frame}=I-\tfrac12(\mathcal L_B g_0)_{\rm frame,unit},
       \qquad v\theta=2-D .                                      \tag{H5}
\]
Here a subscript unit uses the \(g_0\)-orthonormal vectors at \(v=1\). Also \(l_{Li}=0\) by the \(w^{3/4}\) gain.

The limiting Riccati equation is
\(\mathcal D_{L_0}l=\kappa l-l^2-R_{\cdot L\cdot L}\).
Indeed the off-front terms \(\mathcal D_i l_{Lj}+h_i l_{Lj}\) vanish by the same \(w^{3/4}\) conormal bound and \(aNl=o(1)\). Taking its trace and using (3) of GC-017 gives
\[
 v\kappa=\frac{-D+BD+D^2/2+|S_{g_0}B|^2/4}{2-D}=4P_0 .
                                                                  \tag{H6}
\]
The trace-free equation determines \(W_4\). To see directly the independence from a nonhomogeneous exterior screen connection, (H5) in the canonical frame and the angular bracket determine \(vP_L\) entirely as a function of \(\omega\).

For the remaining torsion and transverse trace use the limiting transport identities
\[
 \begin{split}
 \mathcal D_{L_0}h&=\operatorname{div} l-d(\theta+\kappa)-(\theta I+l)h,\\
 L_0\tau_n&=-(\theta+\kappa)\tau_n
                    -2\operatorname{div} h+2|h|^2-2K_{\gamma_0}.
 \end{split}                                                      \tag{H7}
\]
For clarity, (G1) and the bracket first give the torsion equation
\(\mathcal D_L h_i=-e_i\kappa-2l_{ij}h_j-\frac12R_{LNLi}-\frac12 n_{ij}l_{Lj}\).
Vacuum contraction and (G4) replace \(-R_{LNLi}/2\) by
\(\mathcal D_k l_{ik}-e_i\theta-\theta h_i+l_{ik}h_k\). The last products with \(l_{Lj}\) vanish in the limit. For the transverse trace direct contraction of the differentiated n equation gives
\(L\tau_n=2\Re W_2-\kappa\tau_n-2\mathcal D^ih_i-l:n+2|h|^2\).
Gauss and the normal curl identity in the rotated frame give
\[
       W_2-\mathcal P=
       -K_{\gamma}-\tfrac14\theta\tau_n+i\operatorname{curl}_\gamma\tilde h
           + O(w^{5/6}) .                                        \tag{H8}
\]
The error in changing \(W_2\) is bounded by \(C(|c||W_1|+|c|^2|W_0|)\), and the change of the shear product costs \(Cw|\widehat n|\). Consequently \(2\Re W_2-l:n=-2K_\gamma-\theta\tau_n+o(1)\), with no shear trace. The \(aN\tau_n,c_iNh\) terms vanish. This proves (H7). It uses only the bounds of GC-013 and is the calculation of the front trace audit in the manuscript notation.

Two solutions with the same (H2),(H4), including a solution and its dilation, have identical coefficients on the right side of the first equation except h. Along an angular generator the difference norm has damping \((3-Ce)/v\). For \(v_0<v\) it is at most
\[
             C(v_0/v)^{3-Ce}/v_0
\]
by the individual scale bounds. Sending \(v_0\downarrow0\) gives equality. With h fixed the second equation gives the same argument with \(2-Ce\) for \(\tau_n\). This argument compares quantities along each finite truncated angular flow, without differentiating that flow down to zero. Equation (G4) for l then determines \(R_{kLij}\), hence \(W_3\), and (H8) determines \(W_2-\mathcal P\). All entries in (H3) are therefore the same in the two comparison gauges. The equalities hold as functions, hence at all common lower tangential orders. In physical units the frame angular coefficients and connections scale as \(v^{-1}\), the curvature entries as \(v^{-2}\), and \(c,a,l_{Li}\) vanish there. As a sign check the original exterior formulas (10) of GC-011 give \(v h_i=-\eta_{0,i},\ v\tau_n=-C_0\) in these unit screens.

**A nonflat positive-side cell.** Write \(v l=I+Z\) with \(Z=-\tfrac12(\mathcal L_Bg_0)_{\rm frame,unit}\). In the canonical frame \(v P_L=O_\gamma(\epsilon)\), the drift is \(O_\gamma(\epsilon)\), and the spin acts trivially on the identity. Therefore \(v^2\mathcal D_{L_0}l=-I-Z+O_\gamma(\epsilon^2)\). With (H6) the Riccati equation gives
\[
    v^2 R_{iLjL}\big|_0
       =\tfrac12(S_{g_0}B)_{\rm frame,unit}+O_\gamma(\epsilon^2) .
\]
This is nonzero on the stated band for a sufficiently small fixed nonzero seed. The \(W_4\) trace on the positive side is this same trace by (H3), hence an ordinary regular cell at \(u>0\) has nonzero curvature. No assertion of a small scalar polynomial curvature invariant is needed. The scale and size of the cell can be chosen separately for each fixed seed. Its copies below will furnish the shrinking-loop test.


## C. Comparison to every dilation, including the central tube

Use the parameter space of the positive limit. On the annulus
\[
     s=u/v>0,\qquad t=v+u,\qquad \mathbf x=(v-u)\omega,\qquad
     {\mathfrak q}=|\mathbf x|/t=(1-s)/(1+s).
\]
On the core use UE-002's Cartesian \(Y=(Y^0,\mathbf Y)\), with \(Q=|\mathbf Y|/Y^0\); the charts coincide with \((t,\mathbf x)\) for \({\mathfrak q}\ge .65\). Work with the smaller overlap \(Q>.655\) for their exact common formula when desired. In the main annulus \(s\le1/5\) the scale is \(V^-=v\). In the core \(Q\le2/3\) it is \(5Y^0/6\). The two agree on the switch. The extension of the polar coordinates by affine geodesics to \({\mathfrak q}=.57\) has a uniform margin. On every compact positive-scale set sufficiently late approximations use the actual UE-002 normal construction, since the launch scale has receded to zero.

For \(0<d\le1\) define \(\delta_d\) by \((u,v,\omega)\mapsto(du,dv,\omega)\) in the annulus, \(Y\mapsto dY\) in the centre. Here \(du,dv\) mean multiplication of coordinates by the scalar d. The prescriptions coincide on the common formula overlap, so define a map of parameter spaces before any assertion of homothety. Put \(g_d=d^{-2}\delta_d^*g\). In the additional polar-coordinate continuation of the second solution one uses the pulled-back polar geodesics, without assuming they coincide numerically with the first continuation on the inner interpolation band. Use the frame \(X_d=d(\delta_d^{-1})_* X\). Explicitly the components are
\[
   (E,b)_d=d(E,b)\circ\delta_d,\qquad (c,a)_d=(c,a)\circ\delta_d,
   \qquad \Gamma_d=d\Gamma\circ\delta_d,\quad W_d=d^2W\circ\delta_d
\]
where \(\Gamma\) denotes the frame coefficients. Thus the full small bounds in GC-013 and the \(C^3\) Cartesian bounds with one curvature derivative hold in the scaled coordinates uniformly in d. The inducing normalizations are preserved. The traces (H2),(H4) agree exactly, hence so does (H3). In particular no \(v\)-dependent screen rotation or tilt has been left in the initial data for the comparison.

Apply the comparison on \(0<V^-\le T=2.1\), with second solution \(g_d\) available through \(2.9/d\) or larger. Here are the scale and domain checks making the use of GC-014b,c independent of the dilation. They apply without a dilation also to any two limits with the stated reach.

* The annular domain \(0<s\le1/5\) is full in angles and in v down to arbitrarily small scales. The difference energy on each unit shell is
\[
 D_R^2=\int\left(w^{4/3}|\Delta W_0|^2+|\Delta W_1|^2+
                        w^{-1/2}\sum_{h=2}^4|\Delta W_h|^2\right).
\]
It is finite uniformly, using the mixed \(W_0\) estimate separately from its pointwise power. The only inputs at \(u=0\) of GC-014b are (H3) and the lower conormal bounds. Its control \(G_R\lesssim D_R\) for regular coefficient differences includes the weighted \(\widehat n\) difference obtained by angular divergence inversion and a primitive starting away from the front. This uses no initial \(\widehat n\). At the temporary \(s=\eta\) boundary, the regular second entries have zero limiting difference. The possible extreme term tends to zero on a sequence by \(\int_0^{1/5}\int w^{4/3}|\Delta W_0|^2<\infty\) on each compact scale interval. This justifies the front limit before the lower-scale limit.
* In the comparison tube use the global Cartesian tetrad made from the local canonical screen by \((\omega_i,\mathring e_a\omega_i)\), \(F_0=(L+N)/2\), \(F_{\rm rad}=(L-N)/2\). Start at \(Q=.75\), hence \(s=1/7\), at time \(Y^0=\tau\) in each metric. The geodesic tangent is \(F_0-.9F_1\), and b in this paragraph means its affine duration. For terminal \((t,\mathbf x)\), \(Q\le .71\), the flat entering branch of
\[
         (\tau,\omega,b)\longmapsto
                   (\tau+b,.75\tau\omega-.9 b\,\mathbf e_1)
\]
has \(\tau\ge(.9-.71)t/(.9+.75)\). The first zero of \(h(z)=|\mathbf x+.9(t-z)\mathbf e_1|-.75z\) has negative slope at most \(-.04\), by convexity and \(h(t)\le-.04t\). It corresponds to \(.75+.9\omega_1\ge.04\). Restrict to a slightly smaller fixed positive margin in this last bound. The map is injective there since two roots cannot both have negative slope. The scaled Jacobian is uniformly invertible, and the segments stay at \(Q\le .75\) by convexity of the regular timelike cone. The actual chart has the required uniform inverse and coverage through \(Q\le.70\) in either metric by the small \(C^3\) regular estimates on \(Q<.8\), the initial frame estimates and the ordinary variational equations. Local inverse neighborhoods suffice for close pairs, with separated pairs treated by compact separation of model images. Since the start scale is a fixed fraction of the endpoint scale, no long-time stability in a single scale chart is involved.
* At the same tube parameters the two position vectors differ by \(O(e\,t)\) in their Y coordinates, since each is that close to its flat model. Consequently the second scale is at most \((1+Ce)V^-_1\) on these segments. This follows near the switch too because there \(V^-=\max((Y^0+|\mathbf Y|)/2,5Y^0/6)\), a Lipschitz function. These geodesics can first be solved on a slightly enlarged flat target range and then restricted, using \(2.1(1+Ce)<2.9\). Thus both metrics permit the required test neighborhoods. No point later than T in metric one occurs as a source of a difference estimate. Both \(Y^0\) and \((Y^0+|\mathbf Y|)/2\) increase where needed along each future-directed segment, with strict margin from speed \(.9+O(e)<1\). Also
\[
 \frac{d^2}{db^2}\left(|\mathbf Y|^2-.70^2(Y^0)^2\right)
                 =2(.9^2-.70^2)+O(e)>0 .
\]
The portion after entrance through the target in \(Q\le.70\) stays inside this region. This is sufficient for integration without a first-hit Jacobian at a possible tangent entry.
* Prior to that entrance the annular differences are evaluated on a region having a regular collar in both metrics. The same is true for comparing the two matched points in \(2/3\le Q_1\le.70\), since the second chart continues past \(.65\). The cylinder data for tube tetrads and connections therefore use exactly the fixed-ratio \(M\)-trace bound of GC-014b. On the north patch \(\xi_1>1/2\) of \(Q=.70\), with \(\xi\) the endpoint direction of GC-014c, the entering slope is uniformly negative, as required for the overlap trace estimate. The differential estimate for the difference of matched positions and frame transforms is the first-order estimate (U8) of GC-014c. It applies regardless of whether the segment has traversed the centre. At each fixed v the entire \(2/3\le Q\le .70\) cylinder is available, so the connected-cylinder estimate with north-patch trace gives the required overlap bound. This check uses the frame rotation chosen at the front, propagated with \(NR=0\), including its derivatives in the transformed connection.

For completeness write \(\mathfrak E\) for the supremum over \(R\le T\) of \(D_R\) plus the tube \(L^2\) curvature difference on \(R/2\le V^-_1\le R,\ Q_1\le.70\) in rescaled units. GC-014c gives the tube frame and connection difference bounded by \(C\mathfrak E\) and the discrepancy of the tube and equal-annular-label curvature differences bounded by \(Ce\mathfrak E\) in the overlap. The two inequalities are consequences of the transported ODEs plus (U8), with sources in a fixed finite number of preceding shells as verified above. The partition between the two currents on \(.68<Q<.69\) has cost \(Ce\mathfrak E^2\) in each shell, using the common multiplier \(H/V^-\) and \(\mu=0\) there. Multiply by \((V^-)^\delta\) for sufficiently small fixed \(\delta>0\). The lower flux vanishes along averaged levels by the uniform individual bounds. The top flux is nonnegative. The full bulk of the top doubled slab is controlled by the summed errors, yielding
\[
             \mathfrak E^2\le C_\delta e\,\mathfrak E^2 .
\]
The constants do not depend on d or the minimum scale. Smallness yields zero. This is exactly the uncommuted difference application of GC-014b,c. No exterior comparison for the dilated solution was used.

**Identifying the labels.** The resulting isometry to metric two is the identity in polar labels on the annulus. It is the equal-parameter tube map in the core, with equality of the two maps on the overlap by (U8) and the zero trace patch. The normal chart choices eliminate any remaining freedom in Y. Indeed the auxiliary polar geodesics to \({\mathfrak q}=.57\) are uniquely continued from their already identified annular data at fixed v; their scale is nondecreasing towards their endpoints in the chosen reversed time. For \(Z=(\tau,\mathbf X)\), \(|\mathbf X|\le .66\tau\), the anchor and unit-duration initial vector in the polar Cartesian chart are
\[
     (\tau/8,(3\tau/32)\mathbf e_1),\qquad
      (7\tau/8,\mathbf X-(3\tau/32)\mathbf e_1).
\]
Both scale linearly, the anchor lies at \({\mathfrak q}=.75\), and the segments are future timelike, with uniform timelike margin. The anchors and their entire data thus agree. Every required segment ending below T lies in the comparison by monotonicity. It follows by the regular geodesic equation that the Z labels agree. On the interpolation band the cutoff in \({\mathfrak q}\) for \(Y=y_{\rm pol}+\zeta({\mathfrak q})(Z-y_{\rm pol})\) is the same fixed function in both spaces. The strict chart margins permit use of the inverse on the entire smaller band. Thus the isometry is the identity also in Y. This reasoning identifies exactly the canonical chart, including when the auxiliary direction \(\mathbf e_1\) breaks a symmetry of the data.

We have proved
\[
                     \delta_d^*g=d^2g,\qquad 0<d\le1,
                    \quad 0<V^-\le2.1,\quad u>0
                                                                  \tag{H9}
\]
with the central chart included in the notation. It is a statement for every d because each d compares two fixed metrics, without extracting a d-dependent subsequence. Larger scale factors follow by inversion between points in the domain. One may extend the homogeneous open cap to all positive scales by (H9), using any sufficiently small dilation of a target into this domain. The definitions agree on overlaps by (H9). No extension of the inhomogeneous exterior past its given range is needed.

Applying the same comparison to two arbitrary subsequential limits gives the same canonical cap at all required positive scales, together with the identical fixed exterior. This proves independence from the filling and extraction. In the original affine gauges it gives the compact off-front convergence and (D5) of UE-004, with the upgrade to every \(1\le p<6\) by GC-013. Indeed one returns to the original aligned screen by the inverse boundary rotation, common to all limits after the exterior is fixed, while the coordinate metric itself is unaffected by the rotation. The independent construction of the reference can now be ordered as follows. For each input obtain a cap by the auxiliary existence and compactness argument. After the fixed point in GC-027, fix this uniquely determined interior for that input, its marked vertex, the actual emitted sheet and the full GC-024 continuation once and for all. For the instability argument take any other sequence of admissible spatial repairs with the stated bounds. The uniqueness comparison just proved identifies its entire past limit, independently of the auxiliary sequence.

## D. A regular homogeneous Cartesian core and a centre orbit

On \(Q\le.90\) the Cartesian Y variables are homogeneous by (H9) and the classical limit is \(O(e)\) from Minkowski through \(C^{120}\) in scaled units. Between \(.8\) and \(.90\) this is the regular polar chart a fixed distance from the front. In particular the centre is already a regular point of every positive time slice. No point on this line has to be filled in elliptically. If a smooth timelike chart with all derivative bounds is desired, the following local argument supplies it and also allows a symmetry-invariant choice of orbit.

Let \(t=Y^0,\ z=\mathbf Y/t\) and solve for degree-one wave coordinates \(y^\alpha=t f^\alpha(z)\) on \(|z|<.90\), with Dirichlet values \(f=(1,z)\). The principal matrix of the scalar equation multiplied by t is
\[
   A^{ij}=g^{ij}-g^{0i}z_j-g^{0j}z_i+g^{00}z_i z_j
                 =\delta^{ij}-z_i z_j+O(e).
\]
Indeed \(\partial_{ij}(tf)=f_{ij}/t,\ \partial_{ti}(tf)=-z_j f_{ij}/t,\ \partial_{tt}(tf)=z_i z_j f_{ij}/t\). The lower coefficients from \(t\Gamma\) are \(O(e)\). Use the bounded zero-Dirichlet inverse of \((\delta^{ij}-z_i z_j)\partial_{ij}\) on this smooth strictly elliptic ball in \(C^{2,\alpha}\) to \(C^{0,\alpha}\), with any fixed \(0<\alpha<1\). Schauder theory, the maximum principle and perturbation by an operator of norm \(O(e)\) give existence, uniqueness and \(\|f-(1,z)\|_{C^{2,\alpha}}\le Ce\). Higher ordinary estimates through order 115 follow by the corresponding finite-order estimates with the available reserve. The map \(z\mapsto\mathbf f/f^0\) is near the identity, injective by the derivative estimate on a convex ball and covers \(|\mathbf y|/y^0\le.88\). In these coordinates the homogeneous metric components G satisfy the classical reduced vacuum system at \(y^0=1\),
\[
      A^{ij}(G,Z)\partial_{ij}G
         = B^i(G,Z)\partial_i G+C(G,Z)(\partial G,\partial G),
       \qquad Z=\mathbf y/y^0 .
\]
The matrix is strictly elliptic on every smaller ball considered here. Interior estimates and differentiation on a finite nested collection of balls give \(\|G-\eta_{\rm M}\|_{C^m}\le C_m e\) on \(|Z|\le.84\) for every fixed m. This is genuine smoothness there, since the reduced equation has smooth coefficients in its displayed variables and holds through the centre. All reductions agree by ordinary coordinate changes, which are controlled through the original finite reserve on the regular overlaps. Only this timelike subcone is claimed to be smooth to arbitrary order from the elliptic argument. The remainder of the positive side has the prescribed classical finite orders, sufficient for curvature, holonomy and all continuations below.

For the simplest marking take \(p(T)\) on \(Y=(T,0)\). It is a timelike homothety orbit. More generally take \(Y=(T,Tz_a)\) with fixed \(|z_a|\le Ce\). In either case the future unit tangent in the physical orientation is
\[
   {\cal T}= -\,\frac{(1,z_a)}{\sqrt{-g((1,z_a),(1,z_a))}} .
\]
Complete this by projecting the Cartesian spatial basis to \({\cal T}^\perp\) and using the positive inverse square root of its Gram matrix. This tetrad is \(O(e)\)-close to the time-reversed Cartesian tetrad, has constant coordinate entries along the orbit and scales by a common factor under differential dilation. The covariant derivative of each member along \(p(T)\) is \(O(e/T)\). The orbit is sufficient for MS-R2 even if it is not geodesic.

**Intrinsic geodesic centre.** In the unprimed chart \(g_0=e^{2\varphi}q\) with \(\varphi\) invariant, \(t_{\rm ax}=-\cos\theta,\ B=p(t_{\rm ax})\partial_{t_{\rm ax}}+b(t_{\rm ax})\partial_\phi\) with \(p,b\) odd. The rotations about the polar axis and the half-turn \((t_{\rm ax},\phi)\mapsto(-t_{\rm ax},-\phi)\) preserve (H2). The corresponding group of spatial rotations has no nonzero common fixed vector. The comparison in §C, applied to the rotated pullback of the homogeneous metric, yields a unique isometry acting by these rotations in the polar annulus. To apply it, take the canonical q-screen at the front, use the corresponding rotated screen on the second metric, and use both near-flat Cartesian charts in the tube. The \(\mathbf e_1\) anchor need not be invariant. The resulting isometry agrees with the rotation on \(Q\ge2/3\), and is determined throughout by that open germ, using geodesic uniqueness on connected regular sets. By (H9) and the same uniqueness it commutes with dilations, extends to all scales and the isometries obey the group law. More explicitly one can first work below the comparison margin, conjugate by a shrinking dilation, then use the annular germ on overlaps to identify all such maps. The inverse is supplied by the inverse rotation. They preserve \(Q<.90\) since they act by the exact rotations near its boundary, preserve its inner side and are invertible on the homogeneous cap.

The homogeneous wave functions just constructed transform by the same rotation, by uniqueness of the Dirichlet problem on \(|z|<.90\) with its equivariant boundary data. Thus \(\mathbf y=0\) is the common fixed orbit in the smaller timelike region. Its preimage has \(|z_a|\le Ce\) by the inverse estimate. This orbit is geodesic up to reparametrization. Indeed its unit tangent and acceleration are fixed by every isometry, the acceleration is orthogonal to the unit tangent, and no nonzero fixed spatial vector exists. Its affine time is proportional to T. This gives a distinguished marking if desired, independent even of the auxiliary axis of the anchor construction. A fixed homogeneous near-identity displacement supported inside \(Q<.5\) puts this line at \(\mathbf X=0\) if convenient. Use the symmetry-fixed orbit, and project and orthonormalize in the equivariant wave basis for its tetrad. No symmetry of the exterior away from the front was used.

**Time normalization.** The orbit \((T,Tz_a)\) has speed \(c_a=\sqrt{-g((1,z_a),(1,z_a))}=1+O(e)\) in the original \(Y\) coordinates, constant by homothety. In §§E–F and the vertex calculation use for \(Y\) the homogeneous coordinates \((1+(c_a-1)\chi(\mathbf Y/Y^0))Y\), with a smooth cutoff equal to one for \(Q<.1\) and zero for \(Q>.2\). This preserves direction and is invertible by a positive scalar along each ray. It does not change the polar overlap. Thus \(p(T)\) in these sections has reversed proper time \(T\) from the tip, \(\mathbf Y=Tz_a\), and the actual physical unit tangent is \(-(1,z_a)\). The estimates in scaled units change by \(O(e)\), and the function \(V^-\) in the evolution and comparison remains the original one. In particular the vertex emission normalization by \(-2\rho\) in physical time is exact. The coordinate extension at the vertex used for the final repairs can be the same fixed chart change on the anchored Cartesian charts.


## E. Emitting genuine cones, crossing the front and the variable cut

Let \(p_\rho=p(2\rho)\) and use the above tetrad \(({\cal T},{\cal E}_i)\). For \(0<\rho\le1.1\) start every actual outgoing null geodesic at \(p_\rho\), with marked initial tangent \({\cal T}+\xi^i{\cal E}_i\), \(\xi\in\mathbb S^2\), and affine parameter \(\lambda\) zero at the vertex. Denote the family by \(C_\rho\), the required initial cone by \(C=C_1\). Affine time increases towards the physical future. In the regular core \(V^-(p_\rho)=5\rho/(3c_a)\le 11/(6c_a)<2.1\), with a fixed larger margin available. In the annulus \(V^-=v\). Throughout the earlier region \(V^-\) is nonincreasing towards the physical future. Thus these constructions require no late endpoint at the boundary of the comparison interval. We retain the full spatial collar through the crossing separately.

**The first segment.** Write \(\ell=\lambda/\rho\). On \(0\le\ell\le.87\) homogeneity and the ordinary geodesic and variational equations give
\[
  \rho^{-1}(Y^0,\mathbf Y)=({\bf T}(\ell,\xi),{\bf X}(\ell,\xi))
                     =(2-\ell,\ell\xi)+O_{C^{100}}(e).
                                                                  \tag{H10}
\]
The term \({\bf X}(0,\xi)=2z_a\) is allowed in the error. The scaled model stays within \(Q\le .87/(2-.87)<.78\), with regular margins. The formula follows by regular ODE stability on this compact normalized interval, and the functions on the left are independent of \(\rho\) after scaling. At a point of the orbit a q-screen angular variation J has \(J(0)=0,\ J'(0)=\partial_\xi\xi\) in the initial tetrad. In a parallel screen the projected Jacobi equation, in scaled units, yields
\[
     J/\ell=\partial_\xi\xi+O(e\ell^2),\qquad
     \partial_\ell(J/\ell)=O(e\ell).
\]
Indeed the difference from \(\ell\partial_\xi\xi\) is the integral of \(-(\ell-y) R(J,\dot C)\dot C\); the curvature is \(O(e)\) and first \(J=O(\ell)\) follows from the same Volterra equation. The differentiated estimates use bounded curvature derivatives. In physical units the cut metric satisfies \(\lambda^{-2}\gamma_C=q+O(e\ell^2)\), \(\rho\partial_\lambda(\lambda^{-2}\gamma_C)=O(e\ell)\). This rules out conjugate points on the initial segment and controls the vertex normalization.

Here is one explicit inverse in the core. With \(Z=\ell\xi\) the map to \(\mathbf Y/Y^0\) is
\[
       Z\longmapsto\frac{Z}{2-|Z|}+O_{\rm Lip}(e)
                           \quad (|Z|\le .87).                   \tag{H11}
\]
In fact the angular derivative of the error in (H10) vanishes at zero and is \(O(e\ell)\), so the polar derivative controls its Cartesian Lipschitz norm through the origin. The leading radial map has smallest differential singular value at least \(1/2\) and is the gradient of a uniformly convex radial function, giving the same global lower Lipschitz bound. Its boundary sphere has radius greater than .76. A small Lipschitz perturbation remains injective and covers \(|\mathbf Y|/Y^0\le .76\) by the degree of the boundary map. Recover \(\rho=Y^0/{\bf T}(\ell,\xi)\), then \(\lambda=\rho\ell\). At \(Z=0\) all direction labels represent the same regular vertex. Off zero the inverse is ordinary smooth to the available finite order. The proof also works around any selected orbit with \(z_a=O(e)\).

**The affine band.** For a fixed scale R use units R and permit \(\rho/R\) in a small fixed neighborhood of 1. To avoid differentiating singular coefficients in the transverse parameter, keep R fixed when varying the vertex. We use the same symbols \(u,v,\lambda\) in the equations, with each length expressed in these units. The regular ray intersects the common cut \(u=.16\) before leaving \(Q<.78\), since in the model \(\lambda=\rho-.16,\ v=\rho\), and \(\partial_\lambda u=-1\). Here \(\rho\) in the model formula is in units R. The actual data for the next equations at this cut are close to the same flat values, with 98 ordinary derivatives by (H10) and the implicit function theorem. The margin works, for instance, when \(|\rho/R-1|\le .01\). Cover other comparable R by taking narrower overlapping subintervals.

Take \(u\) as independent variable through \(|u|\le.16\), decreasing towards the physical future. Write \(X^\alpha=(u,v,\omega)\), \(P=dX/du,\ P^u=1,\ \lambda'=d\lambda/du\). The equations are
\[
 \begin{split}
  (X^\beta)'&=P^\beta,\qquad
  (P^\beta)'=-\Gamma^\beta_{\mu\nu}P^\mu P^\nu+ A P^\beta
                                      \quad(\beta\ne u),\\
  (\lambda')'&=A\lambda',\qquad A=\Gamma^u_{\mu\nu}P^\mu P^\nu .
 \end{split}                                                       \tag{H12}
\]
Indeed the u component of the affine equation gives \(\lambda''/\lambda'=A\). On \(.95\le v\le1.05\) in scaled units GC-013 gives
\[
 \|\Gamma-\Gamma_{\rm flat}\|_{C^{106}_{v,\omega}}
                        \le Ce(1+|u|^{-1/6}) .                    \tag{H13}
\]
This is a tangential norm at fixed u. The same estimate and strong \(L^p_u C^{106}_{v,\omega}\) convergence for \(1\le p<6\) hold in the common coordinates for the approximants at any **fixed** positive scale. The comparison here is to the model family
\[
       X^\beta=(\rho,\xi),\qquad P^\beta=0,\quad
                       \lambda=\rho-u,\quad \lambda'=-1
\]
in scaled units. The curved limiting family need not have these exact values. In particular no part of this argument designates the hypersurface \(v=1\) as a vertex cone.

On a small fixed tube about these model states, the right sides of (H12), including the scalar equation \(\lambda' = d\lambda/du\), have a bounded Lipschitz constant in the state integrable in u. The error on the model is at most \(Ce(1+|u|^{-1/6})\). Smooth sphere patches are chosen with spare neighborhoods and rotated as needed, and all estimates on their smaller subsets are uniform. The integral equation and Gronwall give existence and uniqueness over the band, with \(O(e)\) errors in the states and \(-1-Ce<\lambda'<-1+Ce\). For derivatives in \((\rho/R,\xi)\) at fixed u differentiate the integral equation. Each highest variation enters linearly with the same \(L^1\) bound, and every other term is a bounded lower variation times a tangential derivative of a coefficient or a smooth model term. Subtracting the model equations and using one more tangential derivative for evaluation at moved points gives errors \(O(e)\) by induction. This proves the model estimates through 94 derivatives and bounds on the u derivatives in \(L^p_u C^{94}_{\rho/R,\xi}\), \(1\le p<6\). The weaker regularity version follows by the same Carathéodory integral equation, without differentiating \(\Gamma\) in u. When (H+) holds these are genuine classical geodesics: their tangent is transverse, so (H12) also proves uniqueness of the continuation of every prior classical geodesic through the front. This uniqueness uses the tangential control in (H13), even if \(\Gamma\) is only Hölder in u.

The null condition and orthogonality to the variations persist. For example \(d\,g(K,K)/d\lambda=0\) and \(d\,g(K,J)/d\lambda=\frac12 J g(K,K)\) for \(K=dX/d\lambda\) and a commuting angular variation at fixed affine parameter. These identities hold separately off the cut and extend by continuity of the metric, tangent and variation. Angular derivatives at fixed u differ from those at fixed \(\lambda\) by multiples of K. In particular there is no possible jump in the inner products at the seam.

After \(u=-.16\), continue through the ordinary regular interval and the spatial collar by the same geodesic equation. In the model the spatial cut is \(u=-\rho\), with \(\lambda=2\rho\). In the actual affine chart it is
\[
             u+v+f(v,\omega)=0 .                                  \tag{H14}
\]
Along the ray the derivative of the left side in u is \(1+O(e)\) in shell units, by the regular estimates on \(f/v\), \(P^v,P^\omega\). The crossing is therefore unique, with \(v/\rho=1+O(e)\), \(\lambda/\rho=2+O(e)\), \(\omega=\xi+O(e)\), including ordinary derivatives through at least 90 in normalized variables. For a smaller fixed relative neighborhood of each crossing one may continue beyond it using the two-sided collar from the exterior. At fixed R narrow \(|\rho/R-1|\) below the collar width divided by a sufficiently large constant when necessary. Then all rays are available up to the same neighborhood of \(u=-1\), with strict margins, in these units. The relative aperture is fixed before smallness of e. The whole construction to the collar is uniform as \(R\downarrow0\) for the **reference**, by the all-scale bounds and the exactly homogeneous positive side. This statement does not claim that one finite repair sees the limiting family at arbitrarily small scales.

**Angular seam, tilt and clock.** Homogeneity before the front, the limits furnished by (H12) and the scaling of the tetrad give exact functions of \(\xi\) independent of \(\rho\),
\[
       v|_F=\rho\,V_F(\xi),\qquad
       \omega|_F=\Theta_F(\xi),\qquad
       \lambda|_F=\rho\,\Lambda_F(\xi),\qquad
       V_F-1,\ \Theta_F-\mathrm{id},\ \Lambda_F-1=O_{C^{92}}(e).
                                                                  \tag{H15}
\]
Here F denotes the rough front. The angular map is a diffeomorphism, by the uniform local inverse bound and degree one. Thus the emitted cone \(C=C_1\) cuts the front in \(v=v_*(\omega)=V_F(\Theta_F^{-1}\omega)\). In the fixed canonical frame write
\[
        K=-\nu\left(N+Z^i e_i+\tfrac14|Z|^2 L\right),
                        \qquad \nu=1+O(e)>0 .
\]
Nullness determines the coefficient of L. The minus sign uses the physical future orientation. The actual seam tangent in the A direction is
\(\partial_A+(\partial_A v_*)\partial_v
=(\partial_A v_*)L+(\delta_A^B-b^B\partial_A v_*)\partial_B\).
Pairing with K determines the angular covector \(Z^\flat\) dual to \(Z^i e_i\) on the cut:
\[
      Z^\flat=\frac{2\,d v_*}{1-b^A\partial_A v_*},\qquad
      \lambda'_F=-1/\nu,\qquad
      \frac{dv}{d\lambda}=-\nu |Z|^2/4 .                         \tag{H16}
\]
The matrix \(I-b\otimes d v_*\) is invertible, its determinant \(1-b^A\partial_A v_*\) is close to 1, and the seam metric in these angle labels is its pullback of \(v_*^2g_0\). Away from the seam \(\lambda'=-1/[\nu(1+c_i Z^i+a|Z|^2/4)]\) on the band. Thus a constant transverse affine speed or fixed angular labeling through the entire band is generally unjustified. A pure angular gauge change on the old wedge must be composed with the actual ray maps in (H12),(H15).

At fixed u the map \((\rho/R,\xi)\mapsto(v/R,\omega)\) from the calculation above is \(C^1\)-close to the identity. For each target \(v=R\), use \(\rho/R\) in the small interval with margin just described. A uniform local inverse in product sphere charts, compact separation for distinct angular labels and the interval margin give a unique inverse at \(v/R=1\) for each \(\omega\). Equivalently, first invert the angular map at fixed \(\rho/R\), then the scalar v map, whose resulting derivative is \(1+O(e)\). The same proof works at fixed u on the collar by its strict relative extension. Any other candidate through the same event in this band would satisfy \(\rho/R=1+O(e)\) by the very same estimates normalized at that candidate's own scale, and is in this inverse domain. The core (H11) overlaps the band on \(.145\le u/v\le .157\). On that band the two descriptions are the same unique geodesics in the regular overlap, and their inverses agree. To handle targets at the arbitrary starting level \(u=.16R\), the regular ODE and (H10) provide a neighborhood on both sides. Restricting to cones with \(\rho\le1\) is made only after this inverse argument in the slightly larger range. A second global check, which identifies precisely the smaller-radius side of \(C_1\), follows next.


## F. Signed charts, nesting, coverage and conjugate points

On the old side take \((\tau,\mathbf X)=(-Y^0,\mathbf Y)\) in the core and \((-(v+u),(v-u)\omega)\) in the annulus, changing in a narrow regular spatial collar to the common signed wave coordinates, with \(\tau=0,\ \mathbf X=2v\omega\) on \(\Sigma_0\). The change in this collar is a scaled \(C^1\) perturbation of size \(O(e)\), since \(y=u+f\), \(f/v=O(e)\) there, and the wave collar and optical change are controlled by the ordinary initial estimates. A cutoff in the relative collar variable has scaled bounded derivatives. On the reference this interpolation is injective over all positive scales. Indeed on the polar Cartesian domain extend the displacement by zero outside a slightly wider collar, using the available two-sided germ, a cutoff outside the comparison range and the value zero at the origin. It has size \(Ce |(\tau,\mathbf X)|\) and derivative bounded by \(Ce\) off the origin. Integration on line segments, split at zero when needed, gives the global Lipschitz estimate, so adding it to the identity is injective and locally invertible off the origin. The signed time is temporal, by the same first-derivative and metric bounds. The identical argument on \(0.4\le V^-\le2\) suffices for each approximant near the actual cone; no regularity of polar coordinates through the filling centre is needed. The spatial side uses the common wave collar and the signed time of UE-003.

At fixed \(-2\rho<\tau\le0\), on \(C_\rho\) put \(\mathbf X_p=2\rho z_a\) and
\(\Xi=(\mathbf X-\mathbf X_p)/|\mathbf X-\mathbf X_p|\).
The map \(\xi\mapsto\Xi\) is \(C^1\)-close to the identity and is a sphere diffeomorphism. Write
\[
 \mathbf X=2\rho z_a+R_\rho(\tau,\Xi)\Xi .
\]
In the core this follows by integrating the velocity and its angular derivatives from the actual vertex, retaining the factor \(\tau+2\rho\). In the annulus outside the final collar \(\tau=-(v+u)\), with \(d\tau/du=-1+O(e)\). Thus passage to fixed \(\tau\) in (H12) uses only its controlled first derivatives. The relative collar change has the same bounds. Since \(\tau+2\rho\gtrsim\rho\) away from the initial segment, the denominator in the direction map is separated from zero there in the chosen units. The inverse function and degree-one argument proves the assertion globally on each sphere. In detail these computations give
\[
 \begin{split}
  R_\rho&=(\tau+2\rho)(1+O(e)),\qquad
  |\partial_\Xi R_\rho|\le Ce(\tau+2\rho),\\
  \partial_\tau R_\rho&=1+O(e),\qquad
  \partial_\rho R_\rho\big|_{\tau,\Xi}=2+O(e).
 \end{split}                                                       \tag{H17}
\]
For the last derivative in the core use exactly \(R_\rho=\rho R_1(\tau/\rho,\Xi)\) and the preceding estimates. In the annulus take a fixed shell R and vary \(\rho/R\) in (H12) at fixed u, then use the implicit equations for \(\tau,\Xi\), with the uniformly invertible differential already proved. The model value is 2 and all first variations differ by \(O(e)\) in these units. Thus no scaling hypothesis for the open exterior occurs.

The \(\lambda\)-derivative of \(\tau\) is positive and near 1 throughout. Angular sections at fixed \(\tau\) are uniformly spacelike, with induced metric comparable to \((\tau+2\rho)^2 q\) under the indicated identification, by (H17), the near-flat metric and the angular inverse. The fixed-affine angular variations give the same metric, because the tangent correction is null and orthogonal. Thus no conjugate point occurs, including at the interface in the sense of the nondegenerate differential of the actual exponential family. At (H+) regularity this is a \(C^2\) embedding off the vertex. Indeed \(\Gamma\in C^{0,\sigma}\) makes \(P',\lambda''\) Hölder continuous by (H12); the mixed first derivatives of P and angular second derivatives of X use only the already bounded fixed-u variations. The equations give \(\partial_u\partial_\xi X=\partial_\xi P\), continuous, as are the corresponding derivatives of \(\lambda\). The \(C^2\) assertion plus the usual inverse on the graph gives the local boundary charts required by MS-R1. With \(\Gamma\) Hölder and (H13) these second derivatives are \(C^{0,\min(\sigma,5/6)}\) by integration of the fixed-u variational bounds. One may decrease \(\sigma\) accordingly.

At fixed time, for a spatial point on \(C_\rho\), the derivative in \(\rho\) of its distance from \(2\rho z_a\) minus \(R_\rho(\tau,\Xi)\) is strictly negative, equal to \(-2+O(e)\). Indeed the centre contributes \(O(e)\), \(|\partial_\rho\Xi|\le Ce/R_\rho\) at such a crossing, and (H17) controls the product. Hence every crossing enters the smaller-radius ball as \(\rho\) increases. There cannot be two crossings, since the second would have to be an exit or a tangency. The distance function's angular formula at a moving centre creates no gap: that point is strictly interior when \(R_\rho>0\), with a whole neighborhood by the lower bound in (H17). At the initial value \(\rho=-\tau/2>0\) the ball consists of the single vertex; this point remains interior for larger \(\rho\) by comparing the \(O(e)\) centre speed to the lower radius estimate. At \(\tau=0\) the balls shrink to the omitted point as \(\rho\downarrow0\). Therefore the closed smaller-radius side of \(C_1\) between its vertex and the punctured spatial face consists exactly of \(0<\rho\le1\) with the above ray labels, the centre included. This also proves global embedding and establishes coverage without any use of a simultaneous point focus of the original optical sheets.

In particular the spatial boundary is the star-shaped cut
\(v^-=v^+=v_\Sigma(\omega)=1+O_{C^{88}}(e)\) in the original spatial angles. The common spatial angle map is close to identity and the radial derivative of the defining function about the spatial origin has positive margin by (H17) and \(|\mathbf X_p|=O(e)\). Its inside is the full punctured smaller-radius side. Everywhere on the earlier retained portion the source scale satisfies
\[
                      c\,\rho\le V^-\le C\,\rho.                   \tag{H18}
\]
This follows on the core from (H10) and on the annulus from \(v/\rho=1+O(e)\). All the relevant scales are within the comparison domain including the slightly larger ray neighborhood. The front, spatial and vertex cuts are distinct. At the front use (H15); at the spatial cut use (H14).

## G. Marked convergence, clock and regular completion

At \(p_1\) choose \(p_j\) with the same Cartesian coordinates in the smooth repaired cores and take the converging tetrad by the same orthonormalization. Use the actual null exponential maps \(C_j\). They have the same regular first-segment convergence, including the Jacobi estimates, by UE-004. Solve (H12) from \(u=.16\) for these data. The strong convergence in (H13) and ordinary variational stability using one additional tangential derivative give
\[
 (X_j,P_j,\lambda_j,\lambda'_j)\to(X,P,\lambda,\lambda')
       \quad\text{in }C^0_u C^{92}_\xi,\qquad
 \partial_u(X_j,P_j,\lambda_j,\lambda'_j)\to
 \partial_u(X,P,\lambda,\lambda')
       \quad\text{in }L^p_u C^{92}_\xi,\quad p<6 .
\]
Here and below \(1\le p\). The limits are the actual variable-seam functions (H12), not the flat states. At \(u=-.16\) restart the regular geodesic equations with the controlled functions of \(\xi\). The fixed regular crossing collar has \(C^{88}\) convergence, with errors \(O(e)\) from its flat model. The slightly higher fixed orders in the earlier argument give \(C^{87}\) control of the regular normalized cut metric and \(C^{86}\) of the near clock. There is no differentiation to high order at fixed affine time through a moving singular value.

Let \(\widetilde\gamma\) be the angular pullback metric at fixed u, using the full spacetime vector \(\partial_\xi X\), including its v component. The marked metric satisfies
\[
 \gamma_C(\lambda,\xi)=\widetilde\gamma(u(\lambda,\xi),\xi),\qquad
 \partial_\lambda\gamma_C
            =(\partial_u\widetilde\gamma/\lambda')(u(\lambda,\xi),\xi).
                                                                  \tag{H19}
\]
The first equality follows by orthogonality of K; it is incorrect in general simply to pull back the old coordinate angular block at variable v. The fixed-u metric derivatives converge in \(L^p_u C^{90}_\xi,\ p<6\), since differentiating once uses only \(\partial_u g,\partial_{v,\omega}g,\partial_\xi P\) and the state, and one extra tangential derivative controls changed positions. Composition in (H19) costs a bounded Jacobian on each ray. For the limiting derivative, first approximate by a continuous field in \(L^p_u C^0_\xi\) by cutting off a small band using (H13), then use uniform convergence of the inverse functions u. Consequently (M4) holds with this true moving seam. The two estimates for a shrinking vertex and a shrinking front band are respectively \(Ce^2\eta^4\) and \(Ce^2\eta^{2/3}\) for \(\int\lambda |S|^2\,d\lambda\) on the stated intervals about 0 and \(\lambda_{F,j}(\xi)=\lambda_j(0,\xi)\), with the same bounds in the limit. These follow from (H10) and \(|S|\le Ce(1+|u|^{-1/6})\) by (H12),(H13),(H19). Raychaudhuri then gives uniform convergence of \(\phi'\) and \(\phi'-1=O(e^2)\) on the compact segment. Under (H+) with uniform convergence of Christoffels, \(\partial_u g_j\) converges uniformly by metric compatibility. The same formulas and \(\partial_\xi u|_\lambda=-\partial_\xi\lambda|_u/\lambda'\) give uniform \(C^1\) convergence of the normalized cone metrics, with the regular vertex quotients read by the Jacobi estimates. This stronger conclusion uses only the zeroth-order uniform Christoffel convergence. For a strong \(L^p_\lambda\) second derivative of the marked metric, if requested, differentiate (H19) once more. The additional terms use \(\partial_u\Gamma\), \(\partial_{v,\omega}\Gamma\), bounded state factors and \(\partial_u\partial_\xi P\), the last given by the first variation of (H12). Thus the optional stated strong normal derivative bound and the tangential bounds suffice, using the same composition argument for \(p<6\).

**Regular clocks.** On the two-sided spatial collar the original incoming time \(v^+\) of the physical future evolution is exactly \(V_R\) by the optical Cauchy data and sign. On the actual old emitted sheet
\[
    v^{\rm near}(\lambda,\xi)=V_R(X(\lambda,\xi)),\qquad
    v^{\rm near}-(\lambda-1)=O_{C^{86}}(e).
\]
The crossing labels agree, \(v^+=v^-\) at \(\Sigma_0\), but need not be 1. In old coordinates a generator in the regular \(V_R\) parameter is \(\partial_{V_R}+\dot U\partial_U+\dot\omega\partial_\omega\), with
\(4\Omega^2\dot U=|\dot\omega-b_R\dot U|_\gamma^2\), \(\dot\omega=O(e)\), \(\dot U=O(e^2)\). The affine rate is the one already integrated by the geodesic equations. There is no general identity \(d\lambda/dV_R=\Omega^2\) here. On the repaired sheets use the genuine future \(v_j^+\) given by UE-003. The unshifted optical clocks and their angular and affine variations converge in this regular region by the collar and geodesic convergence. Near the spatial seam the cone is a graph \(u^+=U_j(v^+,\omega^+)\) with \(U_j+1=O(e)\) through the indicated finite orders, by the regular inverse. The shift \(f_j^+\) need only obey its uniform bounds. The spatial difference \(-v^+-f_j^+-U_j\) has derivative \(-1+O(e)\) and a unique zero at \(v_\Sigma=1+O(e)\). This proof permits the angularly varying seam already required in UE-005 §4. In the future retain \(u^+\ge U_j\) near the crossing, the whole interior at smaller scales, and the (M6) faces as there. The compact region on the repaired past side is its usual radial interior near the emitted sheet and includes the entire \(V^-<.5\) region. This last assertion follows from (H17), the uniform small errors from the model on the fixed collar of \(V^-=.5\), and the fact that the true emitted sheet stays at \(V^->.9\). No simultaneous family of repaired small-scale cones is required.

Choose \(c_*>0\) exactly as in (F), narrowing it first if necessary so the regular neighborhood contains \([2-4c_*,2+5c_*]\), and then require \(e\ll c_*\). Use \(V_0=1+c_*\), \(A_1=2+2c_*, A_2=2+3c_*\). The join \(v^+=V_0\) and its fixed two-sided neighborhood lie strictly between the spatial crossing and \(A_1\) on every generator. The same holds for the reference. On \([A_1,A_2]\) the fixed prescription (F) uses the actual marked cut metric and \(v^{\rm near}\) just proved. It leaves the joins unchanged. Its clock has derivative \(1+O(e)\), is exactly \(\lambda-1\) after \(A_2\) and its affine normalization, nonaffinity and \(C^{80}\) compactification estimates are those of UE-006. The open overlap and signed charts for the later slabs are consequently unchanged. For a prescribed longer completion the intrinsic tests of UE-013 apply directly to this emitted sheet. A profile on the different old hypersurface \(U=-1\) cannot be identified with these marked data merely by equal angle labels.

## H. Earlier side of MS-R1 and MS-R3

Use the punctured spatial inside of the actual cone and the signed chart of §F. In the earlier region the emission parameter \(\rho\) is constant on each emitted sheet and extends at the centre by \(\rho=-\tau/2\). It is locally Lipschitz through that line. In the core this follows from (H11), the Lipschitz dependence of \({\bf T}\) on \(\ell\xi\) and the scaled inverse, and off the centre it follows by the regular first-derivative inverse maps. Each level off the centre is null with physical future normal pointing to smaller \(\rho\), as follows from the flat sign in (H17) and continuity. Thus \(\rho\) is nonincreasing to the physical future along every causal curve, including a curve in the centre set. Indeed on the preimage of that set an absolutely continuous composite agrees almost everywhere in derivative with \(-\tau/2\), by the zero-set derivative property. Equivalently use each off-centre excursion and continuity at its endpoints. In particular on the physical past of a compact earlier set the scale lies in \([\rho_{\min},1]\), \(\rho_{\min}>0\). The closed region here, including initial boundary, is compact by the ray parametrization and the uniform crossing bound. This replaces the old use of \(v^-=-U\) as the emitted-sheet label. The signed temporal function has the correct collar and bounded coordinate speeds on each such compact region. Hence every past-inextendible curve there reaches \(C\), with the regular vertex and axis included. Under (H+) the metric is \(C^1\) and the boundary charts above are \(C^2\) at the front. The Gronwall barrier for a \(C^2\) defining function of C applies, as in MS-R1. All other arguments of MS-R1 on the forward part use only the regular spatial collar, the true future graph and the prepared tail.

For MS-R2 use the homogeneous orbit, constant-component tetrad and nonflat regular cell in §§B–D. A small curvature loop and its connecting paths are in a compact regular subset of the positive side. Their shrinking images under (H9) lie inside the retained domain for small factors by (H18) and the coverage. For MS-R3 escape on the old side away from any finite boundary point forces \(\rho\downarrow0\), by compactness on \(\rho\ge\rho_{\min}\). The actual emitted generator gives a causal path from \(p(2\rho)\) to that point. On the spatial seam \(\rho\asymp v_\Sigma\) at arbitrary small spatial scales by (H14),(H18), where the relevant cone is \(C_\rho\). A sequence reaching the spatial puncture from the future therefore has the same shrinking-centre predecessors. The backwards null paths from the open future end in MS-R3 do not otherwise use the earlier optical labels. The compact-diamond contradiction and the rest of MS-R3 continue with these predecessors. This verifies precisely the uses of a self-similar regular core and a genuine vertex in MS-R1–3 under the stated separate regularity input.

