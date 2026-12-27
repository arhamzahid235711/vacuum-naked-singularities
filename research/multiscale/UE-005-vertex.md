# UE-005. Strong marked cone convergence and the enclosed compact solution

Use the convergence of UE-004 with $k=300$. The evolution from the spacelike face into the physical past carries a superscript minus when confusion with the future evolution is possible. The old cone has $v^-=1$ on the incoming optical annulus in this evolution. Its marked affine parameter from the regular vertex is $\lambda$ and its true direction labels are $\xi$ for a fixed orthonormal tetrad there. On the reference annulus its equations are
\[
 v^-=1,\qquad \omega^-=\Theta(\xi),\qquad \lambda=\lambda_F(\xi)-u^- ,
\]
where $\lambda_F$ is the affine value at the old rough cut and $\Theta=\mathrm{id}$ for the original axis marking. In the relabeled version of UE-004, $\Theta$ accounts for the fixed SR angular change. In particular $\lambda_F=1+O(\varepsilon)$ with high angular derivatives in normalized units, by the regular core and affine equations below. Use the larger pre-truncation ball described in UE-004, or the interior cap construction at the end of this note.

## 1. Genuine vertices and the regular first segment

Write $j$ for a sequence of positive repair radii tending to zero along the convergence in UE-004. In the regular Cartesian core chart, take $p_j$ to have the same coordinates as the limiting vertex $p$. Use the comparison to take a tetrad converging to the marked tetrad at $p$, for example orthonormalise its coordinate components with the correct time sign. These choices are in the smooth vacuum solutions, with $V^-(p_j)=5/3+O(\varepsilon)$, strictly inside the region through $V^-=2$ with an extra open margin. The null exponential map with initial vector $T_j+\xi^i E_{j,i}$ defines the actual outgoing cone $C_j$ with its own affine parameter $\lambda\ge0$. Merely taking $v^-=1$ in a perturbed incoming chart would not prove the existence of such a vertex.

Consider first the compact regular portion to $u^-=.16$ on the original cone, with a small margin at that cut. For the reference this is a smooth family of rays in $Q<.8$, meeting $u^-=.16$ transversely because $du^-/d\lambda=-1$. This follows as well from $Q=(1-.16)/(1+.16)<.73$ there, regularity of the timelike chart and smallness from Minkowski in the intervening compact region. By the ordinary geodesic equation, variational equations and $C^{120}$ convergence in UE-004, the true families from $p_j$ through this cut converge in $C^{95}$ in their affine and angular variables. Here and below such statements on subarcs mean the arcs obtained by keeping fixed small margins at the initial and final cuts. The intersection affine values and the initial derivatives for the next paragraph converge in the corresponding lower norms by the implicit function theorem. In these units all regular deviations, including derivatives from their flat values at this cut, are $O(\varepsilon)$ for sufficiently late $j$. In the reference the affine value there plus $.16$ determines $\lambda_F$, so its angular estimates follow from this regular computation.

Near the vertex the estimates can be taken after division by the appropriate radial factors. For an angular variation $J_A$ with initial derivative the screen direction $\partial_A\xi$ in the tetrad, the Jacobi equation in parallel frames is
\[
 J_A(\lambda)=\lambda\partial_A\xi-
    \int_0^\lambda (\lambda-z)R(J_A,\dot C)\dot C(z)\,dz
\]
with the usual curvature sign, immaterial for the bounds. The first derivative satisfies the differentiated integral. Uniform $O(\varepsilon)$ bounds on the curvature and system derivatives in that compact region give
\[
 \lambda^{-1}J_A=\partial_A\xi+O(\varepsilon\lambda^2),\qquad
 \partial_\lambda(\lambda^{-1}J_A)=O(\varepsilon\lambda)
\]
and convergence including at zero by the same integral applied to the difference. This holds through ample lower angular derivatives. In particular $\gamma_j/\lambda^2=q+O(\varepsilon\lambda^2)$ for the induced angular metric, $\partial_\lambda(\gamma_j/\lambda^2)=O(\varepsilon\lambda)$, and the same holds for the reference. These estimates prove immersion near the vertex and uniform convergence of the normalized first segment. Here $q$ denotes the unit direction metric.

## 2. Crossing the rough cut without an unweighted curvature bound

Omit the minus sign from $u,v,\omega$ in this paragraph. On a product band $|u|\le .16$, $.95\le v\le1.05$ the old and approximate frame bounds give
\[
 \Gamma_j\to\Gamma\quad\text{in }L^p_u C^{106}_{v,\omega},
       \qquad 1\le p<6,\qquad
 \|\Gamma_j-\Gamma_{\rm flat}\|_{C^{106}_{v,\omega}}
                       \le C\varepsilon(1+|u|^{-1/6})             \tag{M1}
\]
for coordinate Christoffels. Here $\Gamma_{\rm flat}$ is the flat polar Christoffel array on the same band. The argument of (D5) gives the stronger $p$ statement by deletion of the middle layer with cost $C_p\eta^{1/p-1/6}$. All comparisons in $C^{106}$ are tangential derivatives. There is no derivative of $\Gamma$ in $u$ in (M1).

Take $u$ as the independent variable on the rays, starting at the regular cut $u=.16$ and decreasing it. Write $X^\alpha=(u,v,\omega)$, $P^\alpha=dX^\alpha/du$ with $P^u=1$, and $\lambda'=d\lambda/du$. For the non-$u$ components $\beta$ the affine geodesic equations are equivalent to
\[
 \frac{d X^\beta}{du}=P^\beta,\qquad
 \frac{dP^\beta}{du}=-\Gamma^\beta_{\mu\nu}P^\mu P^\nu+P^\beta A,
 \qquad
 \frac{d\lambda'}{du}=A\lambda',
 \qquad A=\Gamma^u_{\mu\nu}P^\mu P^\nu .                         \tag{M2}
\]
The initial $\lambda'$ is negative and close to $-1$. The reference solution is $(v,\omega)=(1,\Theta(\xi))$, $P^\beta=0$, $\lambda'=-1$, since $N=\partial_u$ is affine. On a small fixed tube about this solution, the right sides and derivatives in the dependent variables through 95 have a common $L^1_u$ bound by (M1), and the coefficients converge in the indicated $L^p$ norms. Use nested angular charts for the rays. The $L^1$ Gronwall estimate for the integral equations shows the perturbed solutions remain in the tube and converge uniformly in $u,\xi$. In particular $|\lambda'|$ remains between two positive fixed constants, so this parametrisation reaches the other regular side of the band.

Differentiate (M2) in the initial angular label only. At order $m$ the new term is the linearization of the right side on the $m$th variation, with remaining terms combinations of previously bounded variations and derivatives of the coefficients in $(v,\omega)$. The latter have the same $L^1_u$ majorant. Subtracting the two integral equations uses the coefficient convergence in (M1) and one additional tangential derivative for evaluation at the moving positions. Induction yields
\[
 (v_j,\omega_j,P_j,\lambda_j,\lambda_j')\to
     (1,\Theta,P,\lambda_F-u,-1)
                  \quad\hbox{in } C^0_u C^{92}_\xi ,
\]
with convergence of their $u$ derivatives in $L^p_u C^{92}_\xi$ for every $p<6$. The $u$ derivative conclusion uses (M2) again. In particular all derivatives in the initial angular labels in this assertion are at *fixed $u$*. For the first derivatives of the inverse parametrisation one can additionally use $\partial_\lambda u_j=1/\lambda_j'$ and $\partial_\xi u_j|_\lambda=-(\partial_\xi\lambda_j)|_u/\lambda_j'$. No high derivative of a moving singular point is used.

After $u=-.16$ ordinary geodesic stability applies up to and beyond the spatial crossing. Indeed the remaining negative-side band to the initial collar is compact, separated from the front and available with high classical convergence by UE-004. The spatial collar extends a fixed distance on both physical sides by UE-001. By transversality to the spacelike slice, the crossing times, positions, and the geodesic family on a slightly larger fixed regular neighborhood converge in $C^{88}$ in affine and angular variables. For example the crossing affine time is $2+O(\varepsilon)$ with these derivatives in the reference and the approximations. High angular derivatives at this later regular segment are obtained by restarting the ordinary ODE from the *fixed* cut $u=-.16$ with the already controlled angular functions $\lambda_j,\lambda_j',X_j,P_j$ there. No estimate for high fixed-affine angular derivatives in the middle band is required.

## 3. The induced data and the two small contributions

Let $\widetilde\gamma_j(u,\xi)$ be the induced metric on cuts at fixed $u$ in the band of (M2). It is the pullback of the spacetime metric by the angular derivatives of $X_j$ at fixed $u$. By UE-004 and (M2) it converges in $C^0_u C^{90}_\xi$ and its $u$ derivative in $L^p_u C^{90}_\xi$ for each $p<6$. In fact a derivative in $u$ differentiates the metric in the $N$ direction or the bounded tangential directions, or it differentiates a variation field, giving the corresponding derivative of $P_j$. The errors from evaluating at the moving $v_j,\omega_j$ are controlled by a further tangential derivative with the same majorant. The regular unit-scale cut matrices have uniformly positive eigenvalues there.

On the actual marked cut of constant $\lambda$ the angular tangent differs from the fixed-$u$ one only by a multiple of the generator. The generator is null and orthogonal to the cone variations, by differentiating $g(\dot C,\dot C)=0$ along Jacobi variations that vanish at the vertex. Consequently the marked metric is exactly
\[
 \gamma_j(\lambda,\xi)=\widetilde\gamma_j(u_j(\lambda,\xi),\xi),
 \qquad
 \partial_\lambda\gamma_j
    =(\partial_u\widetilde\gamma_j)(u_j(\lambda,\xi),\xi)/
                               \lambda_j'(u_j(\lambda,\xi),\xi).   \tag{M3}
\]
This formula avoids uncontrolled high angular derivatives of the variable affine cuts. To pass to the limit in the second expression, composition with $u_j$ costs a fixed factor in $L^p_\lambda$ for each $\xi$, since both Jacobians are bounded. The norm of a difference *before* composition is controlled in $L^p_u C^0_\xi$. For the remaining composition of the single limiting derivative with $u_j$ and $u$, first approximate it by a continuous field in $L^p_u C^0_\xi$ by cutting off a small interval about zero. The cost tends to zero uniformly in $\xi$ by (M1). For the continuous field use uniform convergence of the inverse maps. This proves convergence in $\sup_\xi L^p_\lambda$ for every $p<6$. Work first on compact subbands of affine time with fixed margins, using the smooth neighboring regions for the two endpoints.

Define
\[
 \phi_j=(\det_q\gamma_j)^{1/4},\quad c_j=\phi_j^{-2}\gamma_j,\quad
 S_j=\tfrac12 c_j^{-1}\partial_\lambda c_j
\]
and use the same definitions for the reference. On any compact interval through the above spatial collar,
\[
 \|\Delta c\|_\infty+\|\Delta(\gamma/\lambda^2)\|_\infty+
       \sup_\xi\|\Delta S(\cdot,\xi)\|_{L^p_\lambda}\to0,
                                     \qquad 1\le p<6.            \tag{M4}
\]
The first two quotients at zero are read by the Jacobi limits. At the vertex, uniformly for all small $\eta>0$,
\[
 \sup_\xi\int_0^\eta \lambda(|S_j|^2+|S|^2)d\lambda
                                      \le C\varepsilon^2\eta^4.
\]
At the rough cut, if $\lambda_{F,j}(\xi)=\lambda_j(0,\xi)$, the separate estimate is
\[
 \sup_\xi\int_{|\lambda-\lambda_{F,j}(\xi)|\le\eta}
                    \lambda |S_j|^2 d\lambda
                   \le C\varepsilon^2\eta^{2/3}                 \tag{M5}
\]
and analogously for the reference. Indeed the fixed-$u$ metric derivative differs from the flat pure-expansion derivative by $O(\varepsilon(1+|u|^{-1/6}))$ using the frame estimates and (M2) with its first angular variation. The inverse cut map has bounded Jacobian. The shear is zero in that flat comparison. Integration gives (M5). These bounds distinguish a shrinking vertex neighborhood and the front layer. The initial *spatial* repair core made a weighted flux contribution of at most $C_M\epsilon_0^2(Ma_{\rm fill}/R)^\delta$ in UE-002. It is separated from this actual marked cone near its spatial crossing and does not supply a third unresolved interval of marked rays.

Finally $\phi_j(0)=0,\phi_j'(0)=1$ and the affine Raychaudhuri equation is
\[
       \phi_j''=-\tfrac12\operatorname{tr}(S_j^2)\phi_j .
\]
The determinant-normalized matrix gives the mixed shear, so its squared norm in the cut metric is $\operatorname{tr}(S_j^2)$. Under the uniform positive normalized metric comparisons the squared trace difference is bounded by $C(|S_j|+|S|)|\Delta S|$ in a fixed $q$ norm. By (M4), the uniform metric convergence and Cauchy–Schwarz, integration of the equation gives uniform convergence of $\phi_j'$ to $\phi'$ on the compact interval. The reference equation here can also be obtained by this limit: the old metric and its first derivative are continuous at the rough cut, and the source is integrable. For all sufficiently small fixed input, $\phi_j'=1+O(\varepsilon^2)$ and similarly for the reference, by the integrated estimates on shear and $\phi_j\lesssim\lambda$ there. Throughout (M4) the supremum is **outside** the one-variable $L^p$ norm. Uniform boundedness of the affine shear at the moving rough cuts is not asserted.


## 4. The enclosed domain up to the future mixed top

The following construction specifies the compact vacuum region, not just its data. Use the smooth developments in both orientations of UE-003, joined over the same regular Cauchy collar, and a common physical temporal function $\tau$ increasing to the future as in that note. It equals $-Y^{-0}$ on the past side and $Y^{+0}$ on the future side outside the initial interpolation, and the physical wave time on a smaller neighborhood of the spatial seam. Constants for ordinary derivatives in this paragraph can depend on the chosen smooth filling, although all low metric comparisons are uniform. Choose a small fixed $c>0$ inside the regular collar margin, for example with $10c<1-c_o$, then the data size sufficiently small compared with $c$. For the continuation (F) this $c$ is exactly $c_*$ of MS-4F, chosen to satisfy all these margins. Put $V_0=1+c$ in the units of the old cone.

### Past side to the spatial cut

Away from the initial core one can use Cartesian spatial coordinates $\mathbf X=\mathbf Y^-$, adjusted to the wave coordinates at the spacelike face by the same interpolation as $\tau$. For precision the only required range on this side is $0.4\le V^-\le 2$, with a fixed initial collar past the spatial face. Outside that collar the Cartesian coordinates are the polar Cartesian pair in the annulus joined to the $Y$ chart at the centre. They are coordinates on the parameter domain. In the collar the change from the signed pair $(-Y^{-0},\mathbf Y^-)$ to the physical wave chart is $O(\varepsilon)$ in scaled $C^1$, by the tilt and initial collar estimates. Multiply the difference by a smooth cutoff equal to one on the spatial face and zero off the collar. On this fixed regular range it extends by another cutoff to a compactly supported $C^1$ perturbation of the identity in $\mathbb R^4$ with derivative size $C\varepsilon$. Such a map is injective by the Lipschitz difference estimate and has a smooth inverse onto its image with the same low bounds. This gives the claimed common coordinate pair $(\tau,\mathbf X)$ there, with $\tau=0$ and $\mathbf X$ the original spatial Cartesian labels at the seam. No global polar coordinates at the small filling centre are needed.

Let $(\tau_p,\mathbf X_p)$ be the coordinates of $p_j$. Thus $\tau_p=-2+O(\varepsilon),\ \mathbf X_p=O(\varepsilon)$. For the true outgoing geodesics from $p_j$ through the spatial crossing, $\tau$ is a strictly increasing parameter. At fixed $\tau>\tau_p$ the spatial directions
\[
  \Xi(\tau,\xi)=
   \frac{\mathbf X(\tau,\xi)-\mathbf X_p}
        {|\mathbf X(\tau,\xi)-\mathbf X_p|}
\]
give a diffeomorphism of the sphere close to the identity in $C^1$. Also the denominator is $(\tau-\tau_p)(1+O(\varepsilon))$, and its derivative with respect to $\tau$ at fixed $\Xi$ is $1+O(\varepsilon)$. Here is the justification. On the regular portion from the vertex, compare the velocity and its first angular variation to the flat values by the geodesic and Jacobi equations in the $C^2$-small Cartesian chart. Integrating the error gives the correct factor $\tau-\tau_p$ for position and angular derivative, including near zero. On the annular band the equations at fixed $u$ in §2 have $P^v,P^\omega$ and their first angular derivatives small, with $(v,\omega)$ close to $(1,\Theta(\xi))$ and $\Theta$ close to identity. Since $\tau=-(v+u)$ there, $\partial_u\tau=-1+O(\varepsilon)$ and $\partial_\xi\tau|_u=O(\varepsilon)$. Thus the change to fixed $\tau$ uses only controlled first derivatives. The Cartesian position is $(v-u)\omega$, and $\tau-\tau_p$ is bounded below by a fixed positive number here. On the remaining regular collar the same estimates follow by ordinary geodesic stability and the small coordinate interpolation. The derivative and position bounds make $\Xi$ a local diffeomorphism of degree one by closeness to the identity, hence a diffeomorphism. These estimates prove global embedding of the marked cone up to the seam and identify its inside as the smaller-radius side of a smooth radial graph $R_j(\tau,\Xi)$ centred at $\mathbf X_p$.

In the portion $V^-\ge.5$ retain the closed region
\[
  \tau_p\le\tau\le0,\qquad |\mathbf X-\mathbf X_p|\le R_j(\tau,\Xi),
\]
including the centre and the vertex by continuity. Retain the entire part of the past development $V^-<.5$ down to the spatial seam. This latter piece is strictly inside the radial graph on the overlap: in the model $V^-=.5$ implies $-\,\tau\le.6$ and $|\mathbf X|\le1$, while the cone radius is at least $1.4$, and these strict margins persist on a small band. The upper bound $V^-=2$ creates no boundary. Indeed $-\,\tau\le 2+O(\varepsilon)$ and the graph encloses only radii at most $2+\tau+O(\varepsilon)$, so $V^-\le5/3+O(\varepsilon)$ on this part. This also verifies coverage by the given coordinate range. At $\tau=0$ the retained portion is exactly the spatial ball enclosed by the marked crossing sphere. The only nonspatial boundary of this past piece is the cone including its apex.

### Future side from the spatial cut

In the forward development $(u^+,v^+,\omega^+)$ near the spatial crossing, the very same true null hypersurface computed above in the common regular collar is a graph
\[
                   u^+=U_j(v^+,\omega^+).
\]
For $1-2c\le v^+\le1+2c$ this follows by the inverse function theorem from the flat model $u^+=-1$ with $v^+=\lambda-1$ and $\omega^+=\xi$. Use a slightly smaller $c$ at the outset to keep that entire band in the known collar, including the slight extensions across the spatial seam. The angular map on the cuts is a diffeomorphism by the same degree-one argument. The graph and its parametrisation have $C^{86}$ deviations $O(\varepsilon)$ by §2, the collar and the high tangential bounds on $f^+$. The true cone embedding and the unshifted labels $v^+,y^+,\omega^+$ there converge in the corresponding lower norms. The shifted graph contains the future-front shift $f^+$, for which only the uniform estimate is needed. No distinguished limiting future-front shift is asserted. The value $v^+=1$ need not be exactly the crossing for the approximants. On the initial cut $u^+=-v^+-f^+(v^+,\omega^+)$ the difference $-v^+-f^+-U_j$ has derivative $-1+O(\varepsilon)$ at fixed $\omega^+$. Its unique zero lies in $|v^+-1|\le C\varepsilon$. This is the same sphere as the one bounding the preceding spatial ball, since both calculations are in the identical solution on the seam.

Keep the forward region up to $V^+=V_0$. In its incoming chart where $v^+\ge1-2c$ take the portion
\[
                          u^+\ge U_j(v^+,\omega^+).
\]
At $v^+=1-2c$ the entire initial-to-interior segment satisfies this with strict margin. For smaller $v^+$ and throughout the central chart retain all points. This gives precisely the smaller-radius side of the cone in the shared spatial collar. The graph lies strictly in its regular part, with no interaction with the positive-$u^+$ central interface. The only new lateral boundary is the actual piece of $C_j$ from the spatial crossing to $v^+=V_0$. The future top consists of the two faces
\[
 \begin{split}
 I_j&=\{v^+=V_0,\quad U_j(V_0,\omega^+)\le u^+\le V_0/5\},\\
 B_j&=\{Y^{+0}=6V_0/5,\quad |\mathbf Y^+|\le(2/3)Y^{+0}\}.
 \end{split}                                                     \tag{M6}
\]
They meet at the common regular rim. After division of lengths by $V_0$ this is the full old portion through the normalized incoming face $v=1$, with its nominal outer corner $u=-1/V_0$ perturbed by $O(\varepsilon)$. The full spacelike disk in (M6) is part of the solution. The two directions of construction supply a common spacelike collar across the seam, so there is neither a missing interior wedge nor an additional boundary at the seam.

### Causal and affine continuation on this compact part

The preceding closed region is compact at every chosen positive filling. The only past characteristic boundary is the genuine $C_j$ from the regular vertex through the indicated corner. It is a one-sided future barrier for causal curves starting on the inside. For example use a local defining function $F$ positive on the outside. Its null gradient gives $dF(Z)\le0$ at the boundary for future causal $Z$, with the orientation fixed by the flat radial graph. The same orientation holds along the whole regular cone by continuity. In a smooth compact collar away from the vertex, maximizing $dF(Z)$ over the causal directions $d\tau(Z)=1$ gives a locally Lipschitz function of position, by the smooth metric and the uniform temporal margin. Its value is zero on the boundary. Hence $dF/d\tau\le C|F|$ near the boundary, and Gronwall prevents crossing outward or reaching the boundary in finite time from a strictly interior point. At the vertex use the regular local null exponential cone. In particular a null normal directed into the region cannot leave on a different generator of the past cone. The same argument uses $U_j-u^+$ on its forward collar. No global boundary of the construction other than (M6) lies to the future.

A causal curve still in the compact region has bounded coordinate speed when parametrized by $\tau$ on finitely many compact charts, equivalently bounded speed in a smooth auxiliary Riemannian metric. Thus it has an endpoint as its bounded time increases to a supremum. An interior endpoint allows continuation. For an affinely parametrised null geodesic set $Z=\dot\gamma/\dot\tau$. Then
\[
                  \frac{d}{d\tau}\log\dot\tau
                               =\nabla^2\tau(Z,Z).
\]
This has a finite uniform bound on that fixed smooth compact region. Consequently a finite affine endpoint has finite limiting velocity as well as position by the geodesic equation, and the geodesic extends in a smooth continuation across (M6). Bounds on the Hessian here need not be independent of $j$. At a null part of (M6) a tangent future geodesic can follow its generator to the rim; that segment is also in the fixed compact region. These assertions isolate the further future completeness problem to the extension past (M6).


## 5. Alternative when the comparison is available only through $V^-<1$

The following endpoint argument is independent of the larger-ball shortcut. Assume that the uniform developments and the comparison of UE-004 are available through *every compact* interval below $1$, with the same all-scale smallness, and that the timelike reference extends over the compact regular diamonds used here. The reference in SR has this extension by self-similarity. The construction gives an approximating sequence even if the limiting central point with $v^-=1$ is outside the established mixed tops. It uses an ordinary Cauchy theorem only on regular compact regions.

Fix a sufficiently small $\delta>0$ and write
\[
 \sigma=1-\delta,\qquad \sigma'=1-\tfrac34\delta,\qquad
 \sigma''=1-\tfrac12\delta,\qquad V_c=1-\tfrac14\delta,\qquad
 T_c=6V_c/5 .
\]
The old physical outgoing cones $U=-\sigma,-\sigma',-\sigma''$ have vertices $p_\sigma,p_{\sigma'},p_{\sigma''}$ in the smooth interior. On the spacelike cap $Y^{-0}=T_c$ their cuts are the spheres
\[
               r=2s_0-T_c,\qquad v^-=s_0,\qquad
               s_0\in\{\sigma,\sigma',\sigma''\}.
\]
Indeed all these radii have ratio to $T_c$ in $(.65,2/3)$ for small $\delta$, so $Y^-=y_{\rm pol}$ there. This is an exact formula in the affine chart since the old optical label is exactly $-U$. Its strict gaps do not require $\varepsilon$ to be smaller than $\delta$. The full closed disk through the largest such sphere is strictly inside the known cap $V^-=V_c$.

In the reversed time orientation, the compact regular diamond of the disk bounded by $U=-\sigma'$ through its vertex lies within the Cauchy development of the larger open disk bounded by $U=-\sigma''$. To check the causal claim, the original label $-U$ is future nondecreasing on that timelike region away from the axis, and extends on the axis as a locally Lipschitz function. In the original Cartesian coordinates it is $(-t_R+|\mathbf x_R|)/2$. Monotonicity across the axis follows by continuity or by its almost-everywhere derivative on a causal curve: on the zero-radius set the radius derivative is zero almost everywhere and $-t_R$ is future increasing there. A backward causal curve therefore remains at $-U\le\sigma'$. Above the cap this set is separated from the rough front. In particular on the regular annular neighborhood between $Q=.65$ and $Q=.75$ one has $-U=(Y^{-0}+|\mathbf Y^-|)/2$. At $Q=.75$ and $Y^{-0}\ge T_c$ this exceeds $\sigma'$ with a fixed margin. Thus a curve cannot go out through that side. Compactness follows from the scale bounds, since $-U\le \sigma'$ bounds the original reversed Cartesian time by $2\sigma'$ and $Y^{-0}\ge T_c$ excludes the missing point. Every past curve meets the cap in the smaller disk by the temporal property and bounded causal speeds in this regular compact region.

Use the same argument with $\sigma<\sigma'$ to obtain a strict spacetime neighborhood of the entire regular segment through $p_\sigma$ above this cap inside that Cauchy development. The cap data of the approximations converge in high ordinary norms on the larger closed disk with a strict margin inside $V^-<1$. Apply ordinary Cauchy stability on the compact reference diamond through the smaller vertex. One way to realize this use is to cover the regular backwards domains from a compact neighborhood of $p_\sigma$ and its cone down to $T_c$ by finitely many wave-coordinate disks. The backward domains are compactly inside the larger open disk at the base. Subdivide the regular time interval into finitely many steps shorter than the local Cauchy times and choose the spatial margins to include the corresponding domains of dependence, using the strict larger-disk margin. Local finite speed and continuous dependence give convergence on each step. On the overlap with the original chart identify by geometric uniqueness from the same Cauchy disk. This gives smooth approximating metrics and ordinary convergence through the selected vertex for this *fixed* $\delta$. The required smallness of the difference and all extension widths here may depend on $\delta$.

Take genuine vertices and marked cones in those regular diamonds and repeat §§1–3 for $v^-=\sigma$. The comparison across the rough cut uses an interior neighborhood of that label for each fixed $\delta$. The reference cones $U=-\sigma$ converge to $U=-1$ in (M4) as $\delta\downarrow0$. In the regular interior this follows from smooth variation of the axis and geodesics, with the same natural direction marking. In (R) their formulas are $v^-=\sigma,\ \omega^-=\Theta(\xi)$ and $d\lambda/du^-=-1$. The coefficients at these labels converge off the front and have the integrable majorants of (M1) uniformly in $\sigma$. The change of variables of (M3) therefore applies also to this variation. On a regular neighborhood of the spatial crossing use the classical reference variation of the outgoing faces. Choosing first $\delta_j\downarrow0$ and then $a_{{\rm fill},j}$ sufficiently small for the $j$th fixed diamond yields the same compact strong convergence to the actual $U=-1$ data. The vertices converge to $p$ in regular comparison charts. The interval beyond each spatial crossing can be supplied by the smooth free continuation in UE-006.

The compact region in §4 then uses the whole smaller diamond, joined at $T_c$ to the known lower part. One may use a temporal function in that diamond continued from the cap by a regular Cauchy chart close to the reference time. The gap between the $\sigma$ and $\sigma'$ cones and the freedom to take the approximation arbitrarily close for fixed $\delta$ keep the true enclosed region inside the new extension. The elementary null graph argument at the seam uses the actual crossing of the $-\sigma$ cone. If only forward compact ranges below $1$ are available, the future initial face can be chosen between $\sigma$ and $1$, for example at $1-\delta/2$ when the crossing labels are sufficiently close to the old ones. Uniform high-order clock preparation over this shrinking margin requires an extra step discussed in UE-006. The preferred larger-ball choice has a fixed positive margin and needs no diagonal bookkeeping of that kind.

