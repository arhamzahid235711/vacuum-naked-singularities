# UE-004. Identification and strong transverse convergence

Use $k=300$ in UE-001–003 and take $m_{\rm tan}=106$ as the target order of tangential convergence of coordinate Christoffels. Take $J\ge600$ usable background orders after all reductions of regularity in the reference construction. Lower orders would suffice for uniqueness. The reserve here permits a $C^{80}$ result on the regular outer cone segment. The identifying input is a *fixed* punctured reference with the properties below. These are separate from the smooth filling theorem. The calculations include the timelike comparison of MS-3 because a bounded sequence of shells alone would not identify that limit.

## Reference assumptions and choice of scales

Use the physical past evolution from the punctured spatial ball. Assume the reference exterior from this ball through its characteristic front is classical off the front, with the coordinate and lower conormal bounds of UE-002 and the curvature bounds through two conormal derivatives of MS-3a. On the timelike side assume the same bounds, plus a regular interior uniformly small in scaled Cartesian $C^3$ with curvature and one derivative small. Assume the common angular cut metric and shift are identified in the same affine $v,\omega$ marking, and the traces of (U1) agree on the reference from both sides. Explicitly the latter list is
\[
 E,b,c,a,h_i,h_L,P_{Xij},l_{ij},l_{Li},
             \operatorname{tr}n,\quad W_2-P,\ W_3,\ W_4 .
\]
One tangential derivative in the trace is sufficient. The comparison below needs no separate trace of $\widehat n,W_0,W_1$. For the application require the reference regular near all the actual comparison cutoffs, including a smooth spatial collar, and available through the slightly larger regular timelike region used for the interior comparison. All small bounds entering uniqueness are denoted by $\varepsilon$, independent of the shell.

In the notation of GC-010 and GC-011 write $(U,V_R,\omega)$ for the original double-null labels with $g=-4\Omega^2dU\,dV_R+\gamma(d\omega-b\,dU)^2$ on the pre-gluing portion. The time-zero ball has $U+V_R=0$, Cartesian radius $V_R-U$. In the reversed evolution,
\[
 v=-U,\qquad N=-\Omega^{-2}\partial_{V_R},\qquad
 f=-v+\int_0^v\Omega^2(-v,z,\omega)\,dz,\qquad
 u=-\int_0^{V_R}\Omega^2(-v,z,\omega)\,dz.                   \tag{R}
\]
Indeed the unshifted $y=u+f$ equals $-v$ on the spatial slice and $Ny=1$. The original face $U=-1$ in the normalized variables is therefore the incoming label $v=1$ wherever this optical chart is regular. The tilt prescription is equivalent on $u=0$ to using the angular screen there and the generator with $Lv=1$. Any remaining round frame rotation between the reference prescription and UE-001 is fixed on each ray by matching the angular projection at the regular spatial cut. This is an $SO(2)$ matrix depending on $v,\omega$, constant along $N$, with small scaled derivatives by the regular cut and frame bounds. Conjugate the reference components by this matrix on both sides. This also gives the same frame transitions as in UE-001.

The conormal reference assertions used here are those of GC-010 and GC-011, not consequences of the new compactness argument. For example the latter bound $W_0=O(\varepsilon w^{-1-.04})$ implies the required mixed square bound since $4/3-2-.08>-1$. The bound $n^\wedge=O(\varepsilon w^{-.04})$ is better than the $w^{-1/6}$ used below. The corrected common curvature trace follows either from the calculation of GC-011 or the independent characteristic identities in front-traces.md. In the latter calculation rotate to the cut by $e_i\mapsto e_i-c_iN$. Since $c=O(w)$, the change in $W_2$ is $O(w|W_1|+w^2|W_0|)=O(w^{5/6})$. Gauss and normal curl give
\[
 W_2-P=-K_\gamma-\tfrac14(\operatorname{tr}l)(\operatorname{tr}n)
                                      +i\,\operatorname{curl}_\gamma h+o(1)
\]
in the stated spin orientation. Thus agreement of those regular traces suffices. The reference hypotheses are satisfied whenever the estimates and compatible gluing of GC-010–011 hold with the finite reserve used here and the following regular interior bounds.

### Regular core and the vertex marking from SR

For the regular timelike region the needed smallness can be read more explicitly from Shlapentokh-Rothman, arXiv:2204.09891, §17, source lines 5832–5967. Use its original Cartesian $t_R=U+V_R$, $\mathbf x_R=(V_R-U)\xi$ before the final angular change, and restrict to $|\mathbf x_R|/(-t_R)\le .90$. Only a compact ratio range separated from the singular front is used. In units of $-t_R$ the Lipschitz metric is $O(\varepsilon)$ from Minkowski, equal to it at the axis. The homogeneous wave-coordinate map there is $W^{2,p}$ close to the Cartesian one on $t_R=-1$ for each fixed sufficiently large finite $p$, hence $C^1$ close by Morrey. Homogeneity gives the corresponding estimates on all compact scale intervals. Metric components $G$ in that chart are $W^{1,p}$ close to the Minkowski components and the metric is smooth in the wave chart by the regular-axis theorem in that section.

For uniform bounds through any fixed finite order, write $\xi_{\rm wave}=(\xi^0_{\rm w},\mathbf \xi_{\rm w})$ for the wave coordinates. On $\xi^0_{\rm w}=-1$, eliminate time derivatives via the degree-zero homogeneity of $G$. This is the section $-1$, despite isolated printed zeroes in the argument. The reduced vacuum equation has the form
\[
 A^{ij}(\mathbf \xi_{\rm w},G)\partial_i\partial_j (G-\eta)
 =B^i(\mathbf \xi_{\rm w},G)\partial_i G+
       C(\mathbf \xi_{\rm w},G)(\partial G,\partial G).
\]
The principal matrix is close to $I-\mathbf \xi_{\rm w}\otimes\mathbf \xi_{\rm w}$ on compact interior balls and uniformly elliptic. All coefficients are smooth functions of their displayed entries and $A$ has a uniform Hölder modulus by the $W^{1,p}$ estimate for $p>6$. The right side is $O(\varepsilon)$ in $L^{p/2}$. Interior elliptic estimates for the smooth solution give $O(\varepsilon)$ in $W^{2,p/2}$ on a smaller ball, hence in $C^{1,\alpha'}$ for some $\alpha'>0$. Interior Schauder and differentiation then give $O_m(\varepsilon)$ in $C^m$ on each still smaller fixed ball, for example through ratio $.84$. The wave chart image covers those compact smaller balls by the $C^1$ bound. This proves quantitative regularity without inferring uniform high-order bounds merely from qualitative smoothness. On regular overlaps the smooth double-null expressions and the change (R) have the corresponding finite smallness by GC-011. The $C^1$ transition to the wave chart gains all the necessary higher derivatives there from the Christoffel transformation law. The normal charts $Z,Y$ of UE-002 can thus be used for the reference as well, applying the same bounded-interval ODE argument on the smooth timelike side.

The angular coordinate used in the final gluing of SR, §18 source lines 5977–5983 and 6200, is induced by a fixed small diffeomorphism $\Theta$ of the sphere, constant along the two coordinate derivatives. Retain $\xi$ for the original direction and write $\omega=\Theta(\xi)$. At the axis point $p$ of $U=V_R=-1$ the Cartesian coordinate tetrad is orthonormal, since $g=\eta$ there and the transition to the smooth wave chart is $C^1$. The rays with $U=-1$ have physical affine tangent $-N=\Omega^{-2}\partial_{V_R}$ off the axis. Its limit in these Cartesian coordinates is $\partial_{t_R}+\xi\cdot\partial_{\mathbf x_R}$ since $\Omega\to1$. In the smooth wave chart the initial tangent thus exists and has unit speed in this tetrad. Integrating the regular geodesic equation to the endpoint shows these curves are exactly the null geodesics of that marked regular vertex. In particular $\Theta$ is an angular relabeling, independent of affine distance. It is essential to account for it when comparing normalized metrics on the direction sphere. The physical affine parameter $\lambda$ from this vertex satisfies $\partial_{V_R}\lambda=\Omega^2$ on this original cone, or $d\lambda/du=-1$ in (R). The regular chart location of $p$ in the time-reversed orientation is $Y^0=2+O(\varepsilon)$, $\mathbf Y=O(\varepsilon)$.

### A margin beyond the original spatial crossing

The pre-gluing domain of Rodnianski–Shlapentokh-Rothman, arXiv:1912.08478v2, Region II theorem at source line 3380, includes $-1\le U<0$ with $0<V_R/(-U)\le a_0^{-1}$, retaining $V_R\le a_0$ as needed. Here $a_0=\underline v$ is the small fixed outgoing gluing parameter in that paper, distinct from the smoothing radius. The angular shift of lines 3675–3695 changes neither $U,V_R$ nor the geometry. The outgoing gluing data at lines 3730–3790 agree on the preceding overlap, the Region III problem at line 3825 and the final restriction near line 4303 use $U=-a_0^2$ as the designated outgoing cone. Constant dilation by $1/a_0^2$ puts that cone at $U=-1$. Thus the punctured spatial annuli before the final restriction are available to any prescribed *fixed* larger radius in the normalized units by choosing $a_0$ sufficiently small beforehand. For instance UE-001 with $V_b=3,L=24$ needs $|x|<96$ and the last spatial cut before dilation has $|U|=V_R=48a_0^2<a_0$ for $a_0<1/48$. A strict margin can be kept by further decreasing $a_0$. The timelike side of the reference is self-similar on all positive scales. For the comparison at the added radii it suffices to have the same induced metric and shift on the two sides of the front. These are the original homogeneous incoming data on the entire pre-truncation segment. The common frame representative there can be chosen by the same fixed cut labeling and screen isometry. The other traces then agree either by the all-scale characteristic transport argument in front-traces.md or by the stationary trace equations of GC-016a continued back over a finite interval. Thus no glued spacetime beyond the original crop is presumed on the basis of the final theorem alone. The retained old cone through a regular neighborhood of the spatial crossing is unchanged. In an application with a specified fixed $a_0$ one can use the smaller margin variant of UE-001 or the alternative compact-diamond argument of UE-005.

Accordingly we can compare through $V=2$ with extra open coverage, for instance through $V=2.1$ inside the available $V_b=3$. This contains the original $v=1$ face and its central vertex strictly inside the comparison range, since $V(p)=5/3+O(\varepsilon)$. A comparison only through $V=1$ would not cover that vertex. Enlarging the spatial data by using their pre-truncation development is used solely to construct and compare the regularizations.


## Compactness and identification on the spacelike side of the front

Take any sequence $a_{\rm fill}\downarrow0$. On compact ranges of positive scales separated from $u=0$ in the annulus the fields have bounded ordinary derivatives through at least 130 by UE-002. In the core apply the bounded-interval differentiated Jacobi estimates there through order 130, using the regular curvature jets through $\ell=151$, the annular derivatives at the earlier anchor and the smooth transition law. These estimates are uniform on compact sets of positive scales. The initial launch patch is below the compact intervals for all sufficiently late terms. The functions $f,z_i$ are uniformly bounded in the high tangential Sobolev norms in those annuli. Arzelà–Ascoli on nested chart patches and a diagonal argument give convergence in $C^{120}$ off the front of a subsequence, including the transition maps with slightly reduced domains. This defines a classical vacuum limit on the two open sides, with the same initial data as the reference on the punctured spatial face by UE-001. The inverse maps persist by the uniform margins. The scale estimates needed for MS-3a pass by restriction to $|s|\ge\eta$ and monotone convergence of the nonnegative integrals.

On every compact scale interval all tangential derivatives through order 110 of the entries of (U1) have $N$ derivative bounded by $C(1+w^{-1/3})$. For the frame and connection this follows from (G2), using the traced equation for $\operatorname{tr}n$ and excluding the incoming shear. For $W_2-P$ the second equation of pair one removes $W_0$ by the product identity. For $W_3,W_4$ the remaining second rows use conormal derivatives of the preceding entries and products with at most two factors of size $O(1+w^{-1/6})$. The $c/u$ coefficient is bounded, so angular operators require only one further conormal order. Integration through $|s|\le\eta$ costs $C\eta^{2/3}$ for all these quantities. Each approximant is smooth. Passing first to the limit off zero and then letting $\eta\downarrow0$ gives common one-sided (U1) traces of the limiting solution in its own marking. In particular this step uses no delta-free curvature assumption on the approximating family.

To identify the exterior, fix an upper incoming scale $v_o$ strictly inside the original spatial domain. On either exterior use the unshifted affine marking
\[
       0<v<v_o,\qquad -v\le y<f(v,\omega),\qquad u=y-f.
\]
A future causal direction with $dv=1$ in the orientation from the spatial face equals $L+\beta N+X^i e_i$ with $4\beta\ge |X|^2$. Therefore
\[
             du/dv\ \ge a-|c|^2\ \ge C\varepsilon u/v
                     \quad\text{for }u<0.
\]
For $dv=0$ the future vector is a nonnegative multiple of $N$. Hence $u v^{-C\varepsilon}$ is nondecreasing. Along any past causal curve from a point with $u<0$, the quantity $-u$ stays at least a positive multiple of $v^{C\varepsilon}$. Since $-u\le Cv$ on the domain and $C\varepsilon<1$, the curve stays away from $v=0$ and from the front. It cannot reach the upper $v$ end to the past. On the resulting compact regular domain the temporal coordinate and bounded causal speeds force a past endpoint on the initial slice. A thin past collar of that punctured slice may be taken with width smaller than a fixed small multiple of the distance to either radial endpoint. Uniform causal speeds there ensure that every future-inextendible causal curve starting in the past collar reaches the slice. Thus each exterior is an ordinary Cauchy development of the same punctured initial ball after adding this collar.

Apply geometric Cauchy uniqueness to these developments. The local Sobolev regularity needed is classical on every compact subset. Equivalently use the common maximal globally hyperbolic Cauchy development. Each normal generator has the same initial affine tangent and the same labels on the initial cut. Its two portions agree up to the minimum of their affine graph endpoints by uniqueness of geodesics in that common development. This proves equality in $v,y,\omega$ wherever both exteriors are present.

Suppose at some point $f_1<f_2$. Follow the generator of the first front backwards while the strict inequality holds. In the other open exterior its tangent is causal by equality to the smaller graph from below and continuity. Hence the negative second shifted label $u_2=f_1-f_2$ obeys the same past power inequality. This excludes meeting the second front, excludes $v=0$, and the bound $|f_1|\le C\varepsilon v$ excludes the initial slice. The angular flow on each compact positive interval is smooth, so there is no other possible obstruction. This contradiction, and interchange of the indices, proves equality of the front graphs. The parallel frames from the spatial face and the null rotation to the common front are then identical. In particular the two exterior (U1) traces agree, hence by the already established matching the two interior (U1) traces agree.

## Interior uniqueness without converting the extreme curvature to an ordinary derivative

The following details give the comparison on the timelike side. Work first in the common annular labels $0<s\le1/5$, $v\in[R/2,R]$ in scale units. For a difference $\Delta$ of frame components define $D_R$ by
\[
 D_R^2=\int\left(w^{4/3}|\Delta W_0|^2+|\Delta W_1|^2+
                       w^{-1/2}\sum_{h=2}^4|\Delta W_h|^2\right).
                                                               \tag{D1}
\]
Use $M=L^2_vL^\infty_uL^2_\omega$ and $S=L^2_{v,u,\omega}$. Let $G_R$ sum the $M$ norms of differences of all the regular (9) coefficients, including the factors $1/u$ on $a,c$ and $w^{-3/4}$ on $C_L$, the $M$ norm of $w^{1/6}\Delta n$, the $S$ norms of the angular derivatives of $\Delta n,\Delta l$ and the $M$ norms of the angular derivatives of $\Delta\operatorname{tr}n,\Delta\widehat l$. The individual bounds ensure finiteness. Then
\[
                             G_R\le C D_R.                       \tag{D2}
\]

Here is the proof. All initial differences other than the untraced shear and extreme entries are zero at $u=0$. Integrate the difference of the traced Riccati equations and one angular derivative. After the common flat coefficient is moved to the left the terms are a deviation times a difference. The deviations in $n$ and its first angular derivative are at most $C\varepsilon w^{-1/6}$. By Cauchy–Schwarz in $u$ against the $S$ angular terms, or by direct integration against $M$ with $w^{-1/6}$, their mixed $L^2_v L^1_u L^2_\omega$ cost is $C\varepsilon G_R$. Thus the trace and its gradient differences have $M$ bound $C\varepsilon G_R$. From (G2) applied to $h_i,c_i,h_L,a$ the corresponding $M$ bounds for $\Delta h_i,\Delta(c_i/u),\Delta h_L,\Delta(a/u)$ are $C(D_R+\varepsilon G_R)$. For example the term $n\Delta c$ consists of a bounded linear coefficient and a deviation times $u\Delta(c/u)$, and $\Delta n\,c$ gains $C\varepsilon u$. Division of the integrated equation by $u$ only averages these regular sources. The $h_L$ equation uses $W_2$ and $|h|^2$.

Next use (G4) for $n$ and the same round divergence inversion as in UE-002. In the angular principal part a changed frame acts only on an angular derivative of the deviation of $n$ since the identity background has zero derivative. Connection changes cancel on the identity. The perturbation of the round operator on the difference costs $C\varepsilon G_R$. In the term with vertical derivatives use the $n$ Riccati equation. The error $\Delta(c_i/u)\,u W_0^{(2)}$ is bounded by $C\varepsilon G_R$ in $S$ using the mixed norm on the second solution, and $c_i^{(1)}\Delta W_0$ costs $C\varepsilon D_R$. Terms from the flat trace use the already improved $\Delta(c_i/u)$. The other linear terms use the trace gradient, the improved $\Delta h_i$ and $\Delta W_1$. Thus
\[
 S(\Delta n,\partial_\omega\Delta n)\le C(D_R+\varepsilon G_R).
\]
The Riccati equation also bounds $S(w^{2/3}N\Delta n)$ by the same right side. Average a starting value over $1/8<s<1/6$ and integrate on the positive half-interval as in UE-002. This gives $M(w^{1/6}\Delta n)$ without taking a shear trace at the front.

All remaining $M$ connection and frame differences now follow from (G2) by radial integration, using the weighted $W_3$ primitive for the $C_L$ estimate. The extra derivative on $\widehat l$ follows from $N\widehat l=-\operatorname{symtf}(n l)$, in which the only linear terms at that derivative level involve $\partial_\omega\Delta\widehat n,\partial_\omega\Delta\widehat l$. All nonlinear products have $L^2_vL^1_uL^2_\omega$ cost $C\varepsilon G_R$, and the initial angular difference is zero. Apply the orthogonal gradient and rotated-gradient estimate of UE-002 to (G4) for $l$ to obtain the $S$ derivatives of the trace and twist. This proves $G_R\le C(D_R+\varepsilon G_R)$ and hence (D2).

Subtract the two systems using the principal operators of solution one. Use $\Delta(W_2-P)$ in pair one only. All source errors relative to the common flat coefficients cost $C\varepsilon D_R$ in $S$, with weight $w^{2/3}$ in pair zero. In fact principal differences are regular coefficient differences times conormal derivatives of the second curvature. Use the mixed $W_0$ norm and the low pointwise bounds for the others. The terms $C_L^{(1)}\Delta W_0$ and $\Delta C_L\,W_0^{(2)}$ use the $w^{3/4}$ gain. The second-row exception becomes $N\Delta P$ plus the differences of the products in UE-002. The former is removed in the corrected pair. By (D2) and the product identities,
\[
 \|w^{-1/4}\Delta P\|_S+\|\partial_\omega\Delta P\|_S
                       +\|uN\Delta P\|_S\le C\varepsilon D_R .
\]
For the angular derivative on the incoming shear difference use $S$, and on the outgoing shear difference use $M$ against $w^{-1/6}$. In the $N$ term use the curvature difference with $u$ or the mixed curvature norm against a regular coefficient difference. The worst remaining squared weighted product uses $1/2+2/6<1$. The changed $m$ acting on $P^{(2)}$ is controlled by its conormal derivatives and the same bounds. Incoming connection products use only indices $\ge2$ above pair zero, or the pair-zero weight there. This proves the stated source estimate.

The uncommuted current of UE-002 on the difference in solution one now gives the negative bulk of (D1) with integrated error $C\varepsilon D_R^2$. The boundary at zero is justified by first retaining $s\ge\eta$. On $s=\eta$ the flux evaluated on $du-\eta\,dv$ has regular second entries $\Delta(W_2-P),\Delta W_3,\Delta W_4$ with zero traces. The weighted $w^{4/3}|\Delta W_1|^2$ tends to zero. Terms from the first entries have an extra factor $a-\eta=O(w)$, and angular terms an extra $c=O(w)$. All tend to zero by the pointwise powers except possibly $w^{7/3}|\Delta W_0|^2$. If $F(\eta)$ denotes the angular and $v$ integral of $w^{4/3}|\Delta W_0|^2$ at $s=\eta$, with comparable regular density, then $\int_0^{1/5}F(s)\,ds<\infty$. Consequently there exists a sequence $\eta\downarrow0$ with $\eta F(\eta)\to0$. Use this sequence on each fixed finite interval of positive scales before the lower-scale limit. This is sufficient for the integrated inequality.


## Timelike comparison and the overlap

Call the limit solution one and the reference solution two. We give details of the timelike argument so that a derivative of a coordinate comparison is not assumed bounded by a curvature difference. Denote by $T$ an upper comparison scale strictly below the constructed top. For solution two use the slightly larger available timelike continuation. All spacetime integrals will use solution one and its scale $V$.

Use the annular Cartesian orthonormal frame on the cylinder $Q=.75$,
\[
 F_0=(L+N)/2,\qquad
 F_i=\omega_i(L-N)/2+\sum_j\mathring e_j(\omega_i)e_j,\quad 1\le i\le3.
\]
The angular sum is invariant under the fixed round frame transitions. Starting at $Y^0=\tau$, direction $\omega$ on the cylinder, take the geodesic with velocity $T_0=F_0-\nu F_1$, $\nu=.9$, and transport the frame in parallel. Match the two solutions by $(\tau,\omega,b_0)$ where $b_0$ is this affine parameter. Write $\Delta_c W$ for curvature-component differences in those parallel frames. The tube covers $Q\le .70$ by the entering branch. The following argument verifies its uniform estimates, including at endpoints near the upper comparison scale.

In the flat case the map is $(\tau+b_0,.75\tau\omega-\nu b_0\mathbf e_1)$. For a target $(t,x)$ with $|x|\le.71t$ the backwards line hits the cylinder at an earlier time $\tau$ solving
\[
               |x+\nu(t-\tau)\mathbf e_1|-.75\tau=0 .
\]
The convex left side is positive at zero and at most $-.04t$ at $t$. Its earlier zero is unique, its derivative there is at most $-.04$, and $\tau\ge (\nu-.71)t/(\nu+.75)$. Restrict to starting directions $.75+\nu\omega_1$ bounded below by a slightly smaller positive constant. The model map on this branch is injective with uniformly invertible differential on the normalized compact portions in use. Any two distinct roots along the same line have opposite entering and leaving signs. A fixed separation of parameters therefore implies a strictly positive separation of images on compact subsets. The geodesic equation and its variational equation give $C^1$ closeness to the flat map of size $C\varepsilon$ on the relevant compact parameters, including their segments from the starting cylinder. Local inverse margins, compact separation and the strict target enlargement $.71>.70$ give the asserted charts and volume comparisons for the perturbed maps. One can prove coverage directly by inverting on a fixed small parameter ball at each flat inverse, using the uniform lower Jacobian bound and the uniform local continuity of the model derivative. The curves and frame transport stay within the regular region $Q<.8$ because the flat segments lie in $Q\le.75$ by convexity.

For the first solution a coordinate argument near an arbitrary last comparison time needs no extra available future margin. Extend the regular $Y$ metric perturbation alone a short scaled distance by the two-face reflection in UE-003 and a finite chart partition, preserving the $C^2$ smallness. At the centre only the time reflection is needed. This permits the preceding parameter inverse argument on full test neighborhoods with constants independent of the distance to the physical chart end. Along every segment used, $dY^0/db_0=1+O(\varepsilon)$ and $|d\mathbf Y/db_0|\le\nu+O(\varepsilon)$. Hence both $5Y^0/6$ and $(Y^0+|\mathbf Y|)/2$ strictly increase wherever the latter is needed. A segment ending at $V\le T$ actually lies on the known side, and the artificial extension makes no contribution. In solution two every matched point lies at worst at a fixed comparable larger scale which is available by assumption. The starting time of every segment is a fixed positive fraction of the ending scale. Finally,
\[
 \frac{d^2}{db_0^2}\big(|\mathbf Y|^2-.70^2(Y^0)^2\big)
                              =2(\nu^2-.70^2)+O(\varepsilon)>0 .
\]
Thus the portion with $Q\le.70$ is one interval, even near a tangent endpoint. This permits estimates by integrals over full segments without a singular Jacobian for the first passage to that ratio.

Define
\[
 \mathcal E=\sup_{0<R\le T}
 \bigg(D_R+\|\Delta_c W\|_{L^2(R/2\le V\le R,\ Q\le.70)}\bigg)
\]
in scale units. It is finite by the individual estimates. A bounded number of earlier neighboring shells costs $C\mathcal E$. Let $\mathcal U$ denote the differences of the components of the parallel frames in the tube coordinates and of their actual frame connections. We prove, on each such shell,
\[
 \|\mathcal U\|_{2,Q\le.70}\le C\mathcal E,\qquad
 \|\Delta_c W-\mathcal R\Delta W\|_{2,\,2/3\le Q\le.70}
                                   \le C\varepsilon\mathcal E,    \tag{D3}
\]
where $\mathcal R$ expresses the annular tensor in the parallel frame at the same event of solution one.

First the initial $\mathcal U$ on the entering portion of the cylinder has $L^2_{\tau,\omega}$ norm bounded by $C\mathcal E$. The initial coordinate coefficients use only the cylinder tangents, the chosen velocity and algebraic inversion with the transversality margin. The initial connection is obtained in tangential directions by the annular formula and the fixed angular derivatives in the definition of $F_i$. The remaining direction is the parallel velocity. All these differences have the fixed-ratio $M$ trace estimate of (D2). There is no normal derivative of an unknown identification. Along the geodesic $T_0=\partial_{b_0}$, the exact equations in the parallel frame are
\[
 \partial_{b_0} F_i^\mu=-(\nabla_{F_i}T_0)^\mu,\qquad
 \partial_{b_0}\Gamma_{ijk}
          =R_{kj T_0 i}-(\nabla_{F_i}T_0)^a\Gamma_{ajk}.
\]
They follow from the bracket and the curvature commutator because $F_i,T_0$ are parallel along $T_0$ and $T_0$ has constant components in this frame. Hence $|\partial_{b_0}\mathcal U|\le C(|\mathcal U|+|\Delta_cW|)$.

On the part prior to first entrance to $Q\le.70$, let $Z_d$ consist of the coordinate position differences $\mathbf y_1-\mathbf y_2$ of matched events in annular Cartesian spacetime coordinates and the differences of the matrices expressing the parallel frames in the respective annular Cartesian frames. Initially $Z_d=0$. The first-order geodesic and parallel equations in those frames imply
\[
 |\partial_{b_0}Z_d|\le C(|Z_d|+|\Delta F_A|+|\Delta\Gamma_A|),
 \qquad |\Delta_c W|\le C(|\Delta W|+\varepsilon |Z_d|).
\]
Here the subscript $A$ denotes equal annular labels in the two solutions. In fact one adds and subtracts the second fields at the same labels as those of the first. Their regular first derivatives are bounded, and for curvature the bound is $C\varepsilon$. A slight continuation of the reference annular coordinates past the compared band is used. These inequalities and the one for $\mathcal U$ prove the first part of (D3). To check the norm conversion, square each integrated bound from the starting cylinder to a target point, use the uniformly bounded rescaled length times the integral of the square, then integrate in the target tube parameters. Fubini and the two Jacobian bounds control the resulting initial integral and the full spacetime integral of the sources. Before first entrance use (D2) and the annular part of $\mathcal E$. After entrance use the tube part of $\mathcal E$. The time scales of all points used belong to a fixed finite collection of preceding shells.

In the overlap $2/3\le Q\le.70$ define $Z_d$ algebraically by the same position and frame differences even when the preceding segment traversed the centre. The following bound holds for all four differential directions.
\[
       |d Z_d|\le C\big(|Z_d|+|\mathcal U|
                              +|\Delta F_A|+|\Delta\Gamma_A|\big). \tag{D4}
\]
Indeed let $B$ be the matrix with columns the parallel frame in tube coordinates, $A$ the annular frame in its own coordinates and $R_f$ the transition from parallel to annular frame components. Then the derivative of the annular position in the tube labels is $A R_f B^{-1}$. Differentiate the identity expressing the two frames at the same point in directions given by the parallel frame. The derivatives of $R_f$ are algebraic combinations of that matrix and the two connection arrays. Subtraction and the bounded first derivatives of the second annular coefficients on the regular overlap give (D4). The corresponding annular chart in the second solution is available even at the lower endpoint $Q=2/3$ because it continues slightly into its regular core.

On the patch $\omega_1>1/2$ of $Q=.70$ the incoming portion of the segment stays in $Q\ge.70$ up to that cut and meets it with uniform transversality since the model derivative there is $-(Q+\nu\omega_1)/t$. The preceding integral estimate therefore bounds the trace $Z_d$ on this patch by $C\mathcal E$ in $L^2_{v,\omega}$. At each fixed $v$ the overlap is a connected compact cylinder in $(Q,\omega)$, since $V=v$ throughout. On it a bound $|dZ_d|\le C|Z_d|+F$ in tangential directions implies that $\|Z_d\|_2$ is controlled by the patch trace and $\|F\|_2$. For a proof, normalize an alleged violating sequence to unit $L^2$. Its $H^1$ norm is bounded and one may pass to a strongly convergent subsequence in $L^2$ and boundary trace $L^2$. Weak lower semicontinuity on each open subset gives $|dZ|\le C|Z|$ almost everywhere for the limit. Almost every radial line from the zero trace patch has an absolutely continuous representative satisfying this inequality, hence zero by Gronwall. Vanishing on the resulting open subcylinder propagates by the same one-dimensional argument on coordinate boxes along all axes, a finite chain covering the connected cylinder. This contradicts the unit norm. Apply this estimate to (D4) before integrating in $v$, obtaining $\|Z_d\|_2\le C\mathcal E$. Moving the second curvature from the matched point to the equal annular labels and changing its frame costs $C\varepsilon |Z_d|$. This gives the second assertion of (D3).

Use the uncommuted conformal current on the Weyl difference in the tube frames, as a Weyl tensor of solution one. Its divergence spinor has size $\le C\varepsilon|\mathcal U|$ in unit scale. In the two tube coordinate expressions subtract the vanishing divergence equations. The differences of directions multiply a first derivative of the second curvature, and differences of connection multiply that curvature, both $O(\varepsilon)$ in this regular region. No derivative of $\mathcal U$ is present. The multiplier of UE-002 has its strictly coercive negative bulk here, up to an integrated $C\varepsilon\mathcal E^2$ error by (D3). Interpolate between this current and the annular difference current on $.68<Q<.69$. The $\mu$ modification is absent on the overlap. The two model multiplier directions differ by $O(\varepsilon)$ in the first physical frame. The curvature identification discrepancy is bounded by (D3), and the pair-one correction by (D2). Thus the partition derivative has $L^1$ cost $C\varepsilon\mathcal E^2$. Either regular overlap bulk controls the other up to integrated $C\varepsilon^2\mathcal E^2$ squared error.

As in UE-002 multiply the combined current by $V^\delta$ for a fixed small $\delta>0$. After the front limit already justified, integrate on $t_0\le V\le R$. The lower flux times $t_0^\delta$ tends to zero as $t_0\downarrow0$, for example along dyadically averaged slices, since the scale-normalized integrated curvature norms and the regular cap bounds are uniform. The upper flux is nonnegative. On a shell at scale $2^{-j}R$ the error costs at most $C\varepsilon (2^{-j}R)^\delta \mathcal E^2$. Summing and dividing by $R^\delta$, the last doubled bulk controls both terms of the norm on that shell. Hence
\[
                            \mathcal E^2\le C_\delta\varepsilon\mathcal E^2.
\]
Smallness implies $\mathcal E=0$. By (D2) the annular frames agree. By (D3) the tube frames in the common coordinates agree. Their identifications coincide on the overlap by (D4) and the zero patch trace. This gives an isometry through the centre. It also respects the canonical normal charts $Z,Y$ wherever these are prescribed, since the earlier anchors and polar initial vectors agree and their geodesics are unique. The argument works at every comparison scale for which the reference timelike margin is available.

## Strong transverse topology

Every subsequential limit has just been identified with the reference, including its normal gauge in the regular cap. In particular one may use an exhaustion by compact regions with convergence in $C^{120}$ off the front. On any product of a compact $v$ interval with the sphere and a sufficiently short $|u|\le c$ band, the frame, inverse frame and their derivatives in $(v,\omega)$ through order 108 converge uniformly including across the front. This follows from their traces and integration of (G2), with $O(1+|u|^{-1/6})$ integrable majorants for the $N$ derivatives. All actual connection coefficients and their tangential derivatives through that order converge in $L^2_u C^{108}_{v,\omega}$. Indeed they have the same majorant and converge off zero, so the excluded layer $|u|\le\eta$ costs at most $C\eta^{1/3}$ in this norm, uniformly in the approximation. This proves also convergence of the $N$ derivatives of the frame and inverse frame in this norm. The metric and its inverse are algebraic in these frames. The coordinate Christoffel symbols, expressed by the first derivatives of the metric, therefore satisfy
\[
 \Gamma_j^{\rm coord}\longrightarrow\Gamma^{\rm coord}
                 \quad\hbox{in } L^2_u C^{106}_{v,\omega}.           \tag{D5}
\]
The extra two derivatives are reserved for chart changes. The corresponding metrics converge uniformly with their tangential derivatives. As a byproduct their Ricci tensors vanish in the distributional limit on this band by the coordinate formula $\partial\Gamma+\Gamma\Gamma$ and strong local $L^2$ convergence. No such conclusion was needed to impose a missing curvature trace. There is no assertion of unweighted $L^2$ convergence for the extreme curvature.

This completes the limit argument under the separate punctured-reference assumptions. The strong estimate (D5), not a pointwise assumption on the shear at a moving cut, is the input to UE-005.

