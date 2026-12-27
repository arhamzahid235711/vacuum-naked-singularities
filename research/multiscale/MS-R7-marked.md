## MS-R7. Identifying a full product from the fixed marked cone

For each reference in Theorem MS we can compare full products without prior agreement on an open earlier piece. Here we identify a second realization of the fixed data. The argument cannot identify those data from a seed alone.

**Product hypotheses.** Take either direct construction or any of the supplied realizations satisfying GC-023 or GC-037 with the stated geometric continuation as the first solution. For the second take a vacuum product of the interior and exterior type in GC-029, with these precise requirements.

* On the interior there are the actual regular axis, with proper time \(2U\), and the homogeneous family of vertex cones up to \(H\), \(-1\le U<0\). Transport the marked tetrad by the dilation differential divided by the dilation factor. At the axis the time vector is its unit velocity. The affine generator is \(-2\nabla U\). Use the same whole marked cut metric at \(U=-1\). Each interior has a second homogeneous optical coordinate \(V_i\) with \(U<V_i<0\), \(V_i\to0\) continuously at \(H\), \(\partial_\lambda V_i>0\) off \(H\), and double-null form as in GC-027g. Write the two a priori different terminal cuts as \(\lambda=\Lambda_i=\rho\Lambda_{H,i}(\xi)>0\), \(\rho=-U\). We do not assume they agree.
* Use the joined affine chart \((U,z,\xi)\), with \(z\) signed outgoing affine distance from \(H\), and the transported vertex labels as Lie angles, constant on the outgoing rays. Require a \(C^{1,\alpha}_z C^{64}_{U,\xi}\) metric for some \(\alpha>0\) on compact parts of the seam with \(C^{64}\) regular sides locally near it **off** the seam. Require \(\Lambda_{H,i}\) of class \(C^{64}\). Elsewhere use at least \(C^8\) regularity, the smooth axis and \(C^7\) finite-cut markings with full rank away from the vertex.
* On the exterior require the full regular optical product of MS-R5a, with its \(V_R>0\) tending to zero at \(H\) and infinity at the end of the marked cone. Use the genuine product topology with \(H\) attached. The two nonaffine clocks need not be identical. The initial metric is compared at **every** marked affine parameter.

Then the solutions from the marked cone are isometric over the marking, onto. In particular the second has the same incomplete end and extension maximality. For the direct solutions these requirements follow from the order choices of MS-0. Near the seam on every compact \(U\)-interval use the old bounded-ratio region, GC-017d, GC-018c and MS-6c at the preliminary orders, and the interior coordinates of GC-027g. In the reversed coordinates, \(U=-v,\ z=-u,\ \xi=\Theta^{-1}\omega\) in the fixed point collars. Here \(\lambda=\rho\Lambda(\Theta(\xi))-u\) near the edge, with \(\Lambda\) of (AR16). The angle map, inverse and affine offset have the requisite orders by MS-7e with \(j\ge70\). Thus at fixed \(z\) the angular change costs no differentiation in a displaced transverse coordinate. The \(64\) orders off the seam near it are available there independently of the requested regularity in the far exterior. The clocks, axis and full product follow from MS-0, GC-024 and MS-R5. For a supplied interior GC-023 and GC-015 give the actual axis and tetrad as in GC-040. The given optical labels have \(\partial_\lambda V_1=\Omega^{-2}>0\) and \(V_1=0\) at the affine endpoint by GC-017 (22). The angular integral estimate after (22) gives the offset to the required orders. The mixed norm follows from (21), and the local ordinary orders on the open sides from GC-023, GC-010 and GC-018. Use the old overlap through the same wedge and MS-R5 for the remaining product. At the marked crossing \(z=\lambda-\Lambda_H(\xi)\) has unit radial derivative, hence gives the stated marking regularity. Only the first solution needs GC-040.

### MS-R7a. The remaining freedom in the homogeneous interior

Let \(\rho=-U\). On each interior cone use its affine parameter \(\lambda\) from the vertex, and angles \(\xi\) in the transported marking. By homothety in either spacetime
\[
 \gamma(U,\lambda,\xi)=\rho^2\gamma(-1,\lambda/\rho,\xi),\qquad
 z_i=\lambda-\Lambda_i,\qquad \Lambda_i=\rho\Lambda_{H,i}(\xi).
\]
Thus \(\gamma\) agrees on the common interior range \(0<\lambda<\min(\Lambda_1,\Lambda_2)\). Before passing to \(z_i\), the metrics have the form
\[
 -2(dU\otimes d\lambda+d\lambda\otimes dU)
       +\gamma_{AB}(d\xi^A+P^A dU)(d\xi^B+P^B dU)-4F\,dU^2 .
                                                               \tag{R7.1}
\]
Indeed \(g(\partial_\lambda,\partial_U)=-2\) at the vertex by the proper time convention, hence all along a generator by the affine variation. The mixed angular products with \(\partial_\lambda\) vanish. Here \(g^{\lambda\lambda}=F,\ 2g^{\lambda A}=P^A\). The other null normal to affine cuts is \(D=\partial_U-P-F\partial_\lambda\).

At fixed \(U\) the torsion \(t_A=-g(\nabla_A\partial_\lambda,D)/2\) and second form \(Y\) for \(D\) agree, by the affine equations and vertex argument of MG through the recovery of \(N\) there. Only integrations on open regular segments are used, locally in angle for a nonconstant last cut. Directly
\[
 t_A=-\tfrac14\gamma_{AB}\partial_\lambda P^B,\qquad
 2Y=\partial_U\gamma-\mathcal L_P\gamma-F\partial_\lambda\gamma .
\]
Thus at \(U=-1\) the differences \(k=P_2-P_1,\ f=F_2-F_1\) satisfy
\[
 \partial_\lambda k=0,\qquad
 \mathcal L_k\gamma+f\partial_\lambda\gamma=0.                   \tag{R7.2}
\]
At any other \(U\) the differences are \(\rho^{-1}k(\xi)\) and \(f(\lambda/\rho,\xi)\).

In fact \(f=b(\xi)\lambda\). The local flow of \(k+f\partial_\lambda\) preserves the degenerate cone metric by (R7.2), including its zero radial components. Its angular map is independent of \(\lambda\). If its radial component is \(r(\lambda,\xi)\), pullback gives the same cut metric with the new radius and a fixed angular change. The area factor acquires the square root of the angular Jacobian, independent of \(\lambda\), and \(S\) acquires \(r_\lambda\) and conjugation. Substitution in (MS.1) leaves \(r_{\lambda\lambda}\phi'(r)=0\) up to this positive Jacobian factor. Here \(\phi'>0\) by MS-IV. Differentiating in flow time at zero gives \(\partial_\lambda^2 f=0\). The trace of (R7.2), with \(\lambda^{-2}\gamma\to q\) and \(\operatorname{tr}_\gamma\partial_\lambda\gamma=4/\lambda+O(\lambda)\), gives \(f=O(\lambda)\) at the vertex. Thus
\[
 \mathcal L_k q=-2bq,\quad
 k(\xi)=w\times\xi+d-(d\cdot\xi)\xi,\qquad b=d\cdot\xi
\]
for constant three-vectors \(w,d\). Indeed the divergence of the trace-free deformation gives \((\Delta_q+1)k=0\) with the rough Laplacian, leaving just the exact and coexact first harmonics.

**Excluding a boost.** Near the tip the symmetry just found is the action of \(\exp(tA)\) on \(\lambda(1,\xi)\), with
\[
                        A(a,x)=(d\cdot x,ad+w\times x).
\]
This follows by differentiation of the Lorentz action. In the **first** metric change the initial tetrad by this map. For each sufficiently small \(t\) it gives identical marked data on a short cone by (R7.2). Use the local solid-cone step of the MG collar proof, before its spacelike graph. Only the smooth vertex and a sufficiently short truncated cone are needed there. It gives an isometry on the future side fixing the vertex, with differential \(\exp(tA)\) there since the images of the initial null velocities prescribe it. In particular this Lorentz map preserves the curvature and its first covariant derivative at the vertex. On the regular open side this follows by isometry, and we then pass to the vertex by continuity of the first differential.

In the vertex tetrad the electric and magnetic Weyl matrices \(E,B\) are each multiples of \({\rm diag}(1,1,-2)\) by GC-040. The magnetic one is nonzero by UE-024. Put \(W x=w\times x,\ D x=d\times x\), using \(D\) here just for this matrix. On bivectors in the ordered pairs \((i0)\), then \((23,31,12)\), the infinitesimal action and the all-lower curvature matrix are respectively
\[
 K_A=\begin{pmatrix}W&D\\-D&W\end{pmatrix},\qquad
 M=\begin{pmatrix}E&B\\B&-E\end{pmatrix}.
\]
For example the spatial part of \(A(e_i\wedge T)\) is \(e_i\wedge d\), represented by \(-De_i\). The second matrix is the vacuum decomposition used in UE-024 with the time index in the vertex tetrad. The first two blocks of \(K_A^t M+M K_A=0\) give
\[
                    [E+iB,W+iD]=0 .
\]
The third eigenvalue of \(E+iB\) differs from the other two. Hence \(w,d\) are both axial. To exclude the remaining boost, use
\[
 {\cal I}=({\rm Rm}\cdot{\rm Rm})^2+({\rm Rm}\cdot{}^\star{\rm Rm})^2>0 .
\]
Indeed the two contractions are \(8(|E|^2-|B|^2)\) and, up to orientation, \(16 E:B\) by summation. The derivative along the unit centre velocity \(T\) is nonzero since \({\cal I}(p(\rho))=\rho^{-8}{\cal I}(p(1))\) and the proper time is \(-2\rho\). Invariance of \(d{\cal I}\) gives
\[
        0=d{\cal I}(A(0,\mathbf e_3))=(d\cdot\mathbf e_3)\,T{\cal I}.
\]
Thus \(d=0\), without requiring a geodesic centre or any spatial derivative of \({\cal I}\) to vanish. Now \(f=0\) on the common open range and \(k\) is an axial rotation, possibly zero. By GC-040 its flow preserves the full first interior metric, its terminal graph and the opposite optical label \(V_1\).

**The two terminal cuts agree.** Both terminal graphs are null. This follows even just from the interior optical description and metric continuity. Locally in \((U,\xi)\) with \(-1<U<0\), write \(V_i=-\delta\) as \(\lambda=L_\delta(U,\xi)\). On each compact coordinate ball \(L_\delta\uparrow\Lambda_i\) uniformly as \(\delta\downarrow0\), by monotonicity and continuity of the limit. For a ball centred at \(x_0\), maxima of \(L_\delta-\Lambda_i-|x-x_0|^2\) tend to \(x_0\) and are interior. Thus \(dL_\delta\) there tends to \(d\Lambda_i(x_0)\). Pass to the limit in the equation \(g_i^{-1}(d(\lambda-L_\delta),d(\lambda-L_\delta))=0\) at those points on the graphs. Extend to \(U=-1\) by continuity.

Suppose \(\Lambda_1<\Lambda_2\) somewhere. The first graph is null also in the second interior there. Indeed the squared length of its defining covector \(d(\lambda-\Lambda_1)\) is
\[
          F+\partial_U\Lambda_1-P\Lambda_1+|d_\xi\Lambda_1|^2_\gamma
\]
by (R7.1). Its difference is zero at the graph since \(k\Lambda_1=0\), taking limits from the common open range. In the second interior's double-null coordinates the graph reads \(V_2=-\rho h_2(\xi)\) by homogeneity. The positive function \(h_2\) extends continuously by zero at the boundary of the strict inequality set. At a positive maximum \(d(V_2+\rho h_2)=dV_2-h_2\,dU\) has squared length \(h_2/\Omega_2^2>0\), contradicting nullness. Here the two defining covectors are proportional and nonzero by \(\partial_\lambda V_2>0\).

If \(\Lambda_2<\Lambda_1\) somewhere, take the positive maximum of \(-V_1/\rho\) on the second graph in the first interior. At that point \(k\Lambda_2=0\), by differentiating the restricted scalar along \(k\), since \(V_1\) at fixed \(\lambda\) is invariant and \(\partial_\lambda V_1>0\). The two squared lengths for this graph therefore agree at that point too. Nullness contradicts the same maximum calculation. This proves equality of the cuts without using a pointwise curvature lower bound on every ray in MS-R6.

By GC-040 the rotation flow \(\Phi_t\) of \(k\) preserves all of \(\gamma,P_1,F_1\) and the common \(\Lambda_H\) throughout the interior in marked affine coordinates. Therefore the map from solution two to one
\[
                (U,\lambda,\xi)\longmapsto
                   (U,\lambda,\Phi_{-\log\rho}(\xi))
\]
is an interior isometry. In (R7.1) the additional angular velocity is exactly \(k/\rho\). This map fixes every marked ray on \(U=-1\). It extends across the regular axis. In smooth charts its differential, tested on \(\partial_U,\partial_\lambda,\lambda^{-1}\partial_A\), tends to the map taking the second time vector to the first and rotating the spatial tetrads by the indicated rotation. The extra angular term in the \(U\) derivative costs \(O(\lambda)\). These limits follow from the Jacobi expansions with bounded initial velocity derivatives, including for possibly accelerated axes. The limiting basis maps give a single continuous differential independently of the approaching direction. For instance they are the weak derivatives of the continuous extension by integration with a shrinking tube removed, whose boundary area tends to zero. The connection transformation law then gives \(C^2\) regularity by the same argument. The inverse has the same properties. Make this angular identification on the exterior too, keeping each solution's own optical clock. In the joined \((U,z,\xi)\) gauges all metric components and first derivatives now agree on \(H\).

### MS-R7b. Crossing \(H\) in a common optical gauge

Work on \(-1\le U\le U_p<0\). Use (R7.1) with \(z\) in place of \(\lambda\), renaming the coefficients \(P,F,\gamma\) in this chart, in particular \(F=g^{zz}\). Primes in this step are \(z\) derivatives. The nonzero twist gives
\[
                   F(0)=0,\qquad F'(0)=2\kappa/\rho>0.           \tag{R7.3}
\]
Indeed on \(H\), \(D=-2\nabla z\) is the generator with \(DU=1\). The acceleration of this gradient is \(2\nabla F=-F'(0)D\), and GC-028b gives the same acceleration with coefficient \(-2\kappa/\rho\). The first jets agree, so the second solution has the same coefficient. All estimates here can depend on \(U_p,\kappa\).

We verify the regularity of a new optical coordinate, since a change of angles on variable cuts can otherwise cost unavailable transverse derivatives. On a short common exterior band let \({\cal Z}=z\partial_z\), \(A_A=\gamma_{AB}P^B\). In this affine chart
\[
 t_A=\Gamma^z_{zA}=-\gamma_{AB}(P^B)'/4,\quad
 \Gamma^z_{zU}=F'+P^A t_A,\quad
 \Gamma^B_{zU}=\gamma^{BC} A'_C/2,\quad
 \Gamma^B_{zA}=\gamma^{BC}\gamma'_{AC}/2,\quad
 \Gamma^U_{z\mu}=\Gamma^\mu_{zz}=0 .
\]
In \(\operatorname{Ric}_{zi}\), \(i=U,A\), the only second derivative in \(z\) occurs in \(\partial_z\Gamma^z_{zi}\). The remaining derivative terms are \(\partial_B\Gamma^B_{zi}-\partial_i\operatorname{tr}(\gamma^{-1}\gamma')/2\). Thus first \(t'\), then \(P''\) and \(F''\) are smooth expressions in the metric, its inverse and jets of total order at most two with at most one \(z\) derivative. In \(\operatorname{Ric}_{AB}\) the only pure second transverse term is \(-F\gamma_{AB}''/2\), by the coordinate principal part of Ricci. Hence the same description holds for \(F\gamma''\). It has zero trace at \(z=0\). Otherwise in a component with a nonzero limit the derivative \(\gamma''\) would have a fixed sign and magnitude at least \(c/z\), contradicting boundedness of \(\gamma'\).

It follows that \(P'',F''\) are bounded and \({\cal Z}\gamma'=O(z^\alpha)\), with tangential derivatives. For an explicit count let \(G\) denote the metric coefficients. Through \(j=16\) the lists
\[
 {\cal Z}^j(G,G'),\qquad {\cal Z}^j(P'',F'')
\]
are bounded through \(62-2j\) tangential derivatives. To induct, \(F/z=\int_0^1 F'(tz)\,dt\) has the previous order bounds with positive lower bound by (R7.3). Use \({\cal Z}^j\) on \((z/F)(F\gamma'')\) to bound \({\cal Z}^{j+1}\gamma'\), and on \(z(P'',F'')\) for the other first derivatives. For the count keep \(64-2j\) tangential derivatives on the first list and two fewer on the second. The Ricci expressions above then give the second list at the next order. The product rule gives \(O(z^\alpha)\) for the positive logarithmic derivatives of \(G'\) and \(O(z)\) for those of \(G\). In the first step use the vanishing trace just proved and the assumed transverse Hölder bound. At subsequent steps each differentiated term has a positive logarithmic derivative or the same vanishing factor. This also gives \(F/z-F'(0)=O(z)\), \(P-P(0)=O(z)\), \(\gamma-\gamma(0)=O(z)\) with the indicated logarithmic and tangential derivatives, by the integral formula and the bounded second derivatives of \(F\).

Use \(y=z\) initially at \(U=-1\), propagating each cut by a null graph \(z=Z(U,\xi,y)=yW(U,\xi,y)\). Nullness for (R7.1) is precisely
\[
 W_U=-W(F/z)(U,yW,\xi)+P(U,yW,\xi)\cdot d_\xi W
           -y|d_\xi W|_{\gamma(U,yW,\xi)}^2,\qquad W(-1,\xi,y)=1 .
                                                               \tag{R7.4}
\]
On every compact positive \(W\)-range with bounded angular momentum the right side as a function of \((U,\xi,W,p)\), \(p=d_\xi W\), differs in \(C^{13}\) by \(O(y)\) from
\(-2\kappa W/\rho+P(0)\cdot p\).
The same difference estimate holds with up to two \(y\partial_y\) derivatives at fixed \((U,\xi,W,p)\), since \(W\partial_W\) on the metric factors and \(y\partial_y\) there are \({\cal Z}\). The limiting solution is \(W_0=\rho^{2\kappa}>0\).

Here are details ensuring a single band up to \(U_p\). For right side \(\mathcal H\) solve the characteristic equations for angle, value and covector in local canonical coordinates, with derivatives in \(U\) equal to
\[
          -\mathcal H_p,\qquad \mathcal H-p\cdot\mathcal H_p,\qquad
                        \mathcal H_\xi+p\mathcal H_W .
\]
At \(y=0\) these give the regular flow of \(-P(0)\), \(W_0\) and zero covector. On a compact tube around this flow the differences of the vector fields through twelve derivatives are \(O(y)\). Gronwall gives \(O(y)\) error for the solution for all \(U\) when \(y\) is small, excluding exit. The first variations have bounded inverses for the angular projection by closeness to the limiting ones. The sphere projection is onto and one-to-one by local inversion and degree one. Differentiating the ODE in initial angle and \(\log y\) through total order eleven with at most two logarithmic slots gives \(O(y)\) differences as well. At the highest variation the matrix is the bounded first derivative of the vector field, and each lower product in the difference has either a coefficient difference, a positive parameter derivative of a coefficient, or a lower variation difference. The same count allows a \(U\) derivative by the equations. Inverting the projection preserves these estimates by differentiating the inverse identity. The covector equals \(d_\xi W\), since along characteristics the difference of the initial-label differential of \(W\) and the covector paired with the differential of the angle solves the homogeneous scalar equation with coefficient \(\mathcal H_W\) and zero initial value. Thus (R7.4) holds and
\[
 Z_y=W+y\partial_y W=W_0+O(y),\qquad
 Z_{yy}=y^{-1}\big[(y\partial_y)^2+y\partial_y\big]W=O(1)
\]
through eight angular orders, with a bounded \(U\) derivative of \(Z_y\).

The new double-null lapse squared is \(Z_y\), the shift is \(-P+2\gamma^{-1}d_\xi Z\), and the metric on cuts is \(\gamma(U,Z,\xi)\). All have bounded first derivatives through at least seven angular orders. For instance in a \(y\) derivative use \(\gamma'(U,yW,\xi)Z_y\), with each angular chain derivative on the first factor using a tangential derivative or \({\cal Z}\) times a derivative of \(\log W\). The same bounds give the seven orders on all connection entries in GC-001. These statements are uniform for \(0<y\le y_p\) for some \(y_p>0\). The equations of GC-001 hold on the regular open rectangle and the required traces are the one-sided values, with the initial lapse and metric fixed on \(U=-1\). On \(y=0\) the common data are \(\gamma(0),\,\Omega_y^2=W_0,\, b=-P(0)\), where \(\Omega_y\) denotes the new lapse. At the corner the torsion agrees by the affine first jet, the common \(Z_y\) and its angular gradient. Indeed \(d_\xi Z=0\) there, and the formula for \(\partial_y b\) uses just those values and \(P'\). Thus GC-001 gives equality on the whole small rectangle. Integration of \(Z_y\) from zero identifies \(z\) itself. This is a common exterior neighborhood of \(H\), compatible for all compact \(U\)-intervals. The construction uses no uniform lower bound for \(y_p\) as \(U_p\uparrow0\).

### MS-R7c. Onto comparison

Take the open exterior \(A\) of either product with past faces
\(\Pi=H\cup(C\cap\{V_R\ge0\})\), restricted to the exterior range of \(U\), where \(C\) denotes the marked cone. The relative topology includes the corner. The preceding identification and the regular marked collar argument of MS-R4 give a common relative neighborhood \(O\) of \(\Pi\). For the latter argument start at a small positive affine cut within the common neighborhood, then use the identical marked data to every finite distance. The tangential connections are determined from that starting cut by the regular constraints. The timelike gauge is fixed by the normalized null normals on the marked cuts. Hence the identifications coincide on the overlap by geodesic uniqueness on the regular side. To use an ordinary marked cut there one can instead use \(z=\lambda-\Lambda_H(\xi)\) on \(C\), a common affine origin on each ray, and start at constant small \(z>0\).

For clarity we check the past and escape conditions for the argument of MS-R4 now that the punctured spatial face is replaced by \(H\). Both \(U,V_R\) are nondecreasing to the future. A past from any fixed point is in a compact product including the faces, locally uniformly up to those faces. On regular rectangles the causal inequality gives
\[
 |d\xi-b\,dU|_\gamma\le 2\Omega\sqrt{dU\,dV_R}
\]
in the future orientation. Near \(H\) use the same inequality with \(y\) and the bounded lapse and shift of MS-R7b. Once sufficiently near \(H\) a past curve stays in this band, since \(y\) is nonincreasing to the past and the band covers all smaller \(U\) through \(-1\). The speed bounds in \(U+V_R\) or \(U+y\) give endpoints for all inextendible past curves, necessarily on the faces. Closed compact diamonds and global hyperbolicity in \(A\) follow directly from the positive regular rectangles between interior endpoints and the temporal function there. A limiting past segment from a point of \(\Pi\) stays in \(\Pi\) by the same optical inequalities, including at the corner.

Thus \(W=\operatorname{int}_A\{p:K_p\subset O\}\), in the notation of MS-R4, contains a full relative interior collar of every point of \(\Pi\) and is a past set in both exteriors. In the compactness argument for this assertion pass to the limit on the regular rectangles and the common band, cutting curves at a fixed small \(y\) if needed. The part outside this band in a compact product is separated from \(V_R=0\). A common spacelike Cauchy graph in \(W\) and PC therefore give the paired spacetime, as in MS-R4. Only the regular open parts enter PC.

Neither exterior can have a first future timelike exit in the paired spacetime. Indeed the initial segment after the common Cauchy surface has \(U\) and \(V_R\) bounded away from their past endpoints, so escape forces \(U\uparrow0\) or \(V_R\to\infty\) along a subsequence. In the first case take past generators at fixed \(U,\xi\) to \(H\). In the second take the past generators of constant \(V_R\) to the marked cone. Each of these past curves has endpoint escaping every compact subset of \(\Pi\). Their intersections with the common Cauchy surface lie in its compact intersection with the causal past of the proposed exit point. The locally uniform compact past bound contradicts the escape of the endpoints. Both embeddings are therefore onto. The common isometry already agrees with MS-R7a in the joined affine collars, so the isometry across \(H\) has the required differentiability. This proves the product identification. It implies no uniqueness for arbitrary rough developments. \(\square\)
