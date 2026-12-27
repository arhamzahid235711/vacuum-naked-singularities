# GC-006R. A direct marked maximal-development theorem for a regular null cone

**Scope and status.** The argument below replaces GC-006.md. It proves a conditional uniqueness and maximality theorem for cone data admitting at least one classical development as defined here. This is an independent proof in the style of Sbierski arXiv:1309.7591, §§3.1–3.3, adapting the maximal common development to *past sets* and giving the local comparisons by a curvature energy argument. The proof needs no local existence theorem at a vertex, no smoothing of a spacelike graph and no abstract Sobolev maximality theorem. The cap and gluing provide the first development separately. No claim of novelty has been checked. The result does not cover the low regularity of the original naked solution.

## 1. Statement and markings

Use a fixed orthonormal frame at a vertex, with future unit timelike vector $e_0$ and unit spatial directions $n\in\mathbb S^2$. The marked cone has affine parameter $0\le s<\infty$, all directions identified at zero, and generators starting at $e_0+n$. Write $F(s,n)$ for its exponential parametrization and $q$ for the round metric of directions.

Consider developments with the following properties.

* The connected, time oriented, second countable Hausdorff interior is a globally hyperbolic vacuum spacetime of class at least $C^4$ in a $C^5$ atlas. Equivalently one can impose a further local regularity condition inherited by open isometric charts, for example $C^6$ in a $C^7$ atlas or $\mathcal H^6_{\rm space,loc}$ as in Chruściel arXiv:1112.5779v2 Definition 2.1. For the latter the spatial Sobolev embeddings give local $C^4$ metrics. More explicitly the order $k$ time derivatives have spatial regularity $H^{6-k}$ and continuous dependence for the lower orders, giving continuous joint derivatives through order four. Interior isometries between such local charts have at least $C^5$ regularity by the connection equation.
* The attached space is Hausdorff and second countable. The marked exponential cone is embedded, closed and its only past boundary. Near every boundary point the space has the ordinary local future-side geometry, with a $C^6$ metric in a $C^7$ atlas locally extendible with this regularity across the cone. This means the full solid local future cone at the vertex and the local one-sided neighborhood along the regular sheet. The ambient continuation need not be vacuum. There is no assumption at infinite parameter beyond the embedded closed cone condition.
* Every past-inextendible causal curve in the interior has a past endpoint on this attached cone.

A marked embedding is an injective time-orientation preserving isometry of the interiors with a continuous extension mapping the cone by its markings. It suffices to start with $C^1$ interior isometries. We prove below that they automatically agree on a canonical collar. Compare developments with the same conformal cut metrics with the same affine marking. Equivalently compare the full induced metrics, since the vertex-normalized Raychaudhuri equation recovers the determinant factor from the conformal metrics.

**Theorem.** If this class is nonempty, there is a member into which every other member embeds over the marked cone. It is unique up to marked isometry. Each such embedding is unique and its interior image is a past set. In particular any exactly realized exterior and trapped surfaces in one development are present in the maximal one. The class in the theorem is fixed in advance, including any specified extra local regularity. The condition of having at least one member is essential to this proof.

The argument uses the usual basic causal facts for $C^4$ metrics, in particular convex normal neighborhoods, push-up, compact diamonds and closure of the causal relation in a globally hyperbolic spacetime. All these facts hold with far less differentiability. No causal result at a merely continuous metric is needed.

## 2. Tangential comparison at the cone

Let $L=\partial_s$, $\bar L$ the other future null normal to a cut with $g(L,\bar L)=-2$, $e_A=\partial_A F$ the angular tangents, and $\gamma=\phi^2 c$ with $\det_q c=1$. Near the vertex $\phi/s\to1$. The conformal data fix $S=c^{-1}\partial_s c/2$ and the scalar equation $\phi''=-\operatorname{tr}(S^2)\phi/2$ with data $0,1$. Thus $\gamma$ and $X=\gamma'/2$ agree. Write $\theta=\operatorname{tr}_\gamma X$, $z_A=-g(\nabla_A L,\bar L)/2$, $N_{AB}=g(\nabla_A\bar L,e_B)$, $T=\operatorname{tr}_\gamma N$, $W=N-T\gamma/2$.

The vacuum affine null constraints used here are precisely the first outgoing equations of the manuscript, also checked against Czimek arXiv:2610.35836v1 Proposition 2.6. In coordinate tangents the relevant equations are
\[
 z'=-\operatorname{div}\widehat X+\tfrac12d\theta-\theta z,\qquad
 N'=\tfrac12\theta W+(\widehat X,W)\gamma+\tfrac12T\widehat X+
 \nabla z+(\nabla z)^t+2z\otimes z-K_\gamma\gamma.
\]
Taking the trace with $\partial_s\gamma^{-1}=-2X^{\sharp\sharp}$ gives $T'=-\theta T+2(\operatorname{div}z+|z|^2-K_\gamma)$. Consequently $(\phi^2\delta z)'=0$ and then $(\phi^2\delta T)'=0$ for differences. The vertex bounds below force both constants to be zero. Finally
\[
 (\delta W)'=\tfrac12\theta\delta W+(\widehat X,\delta W)\gamma,\qquad
 (\phi^2|\delta W|_\gamma^2)'=0 .
\]
For the second equation use $(\gamma^{-1}\delta W)^2=|\delta W|_\gamma^2\operatorname{Id}/2$ on a two-dimensional cut. Again the vertex limit forces equality.

To check the vertex bounds use regular coordinates with $g(p)=\eta$ and Christoffels zero at $p$, attainable by linear and quadratic coordinate adjustments. The geodesic flow has $C^5$ dependence on the initial data. The angular derivatives through order three of the acceleration vanish at zero and their $s$ derivatives are bounded by the differentiated ODE. With the corresponding loss of one power per radial derivative through two derivatives this gives
\[
 F=s(1,n)+O(s^3),\quad L=(1,n)+O(s^2),\quad
 s^{-1}d_n F=(0,dn)+O(s^2).
\]
For the third expression retain two angular derivatives. Solving the normal equations with these normalized tangents gives $\bar L=(1,-n)+O(s^2)$ with the same two derivative bounds. In angular components $\gamma=s^2(q+O(s^2))$, $z=O(s^2)$ and $N=-s q+O(s^3)$. Hence $T=-2/s+O(s)$ and $|W|_\gamma=O(s)$.

All tangential covariant derivatives of the adapted frame therefore agree. Explicitly,
\[
 \nabla_A L=X_A{}^B e_B+z_A L,\quad
 \nabla_A\bar L=N_A{}^B e_B-z_A\bar L,\quad
 \nabla_Ae_B=\nabla^\gamma_A e_B+\tfrac12(N_{AB}L+X_{AB}\bar L).
\]
Use also $\nabla_L e_A=\nabla_A L$, $\nabla_LL=0$ and $\nabla_L\bar L=2z^\sharp$. Thus for $R_{abcd}=g(R(e_a,e_b)e_c,e_d)$ the components with first pair $LA$ or $AB$ agree by the curvature formula for two tangential derivatives. For $L\bar L$ the components with both last indices tangent agree by pair symmetry. For remaining last pairs $A\bar L$ and $L\bar L$ use $\operatorname{Ric}(\bar L,A)=0$ and $\operatorname{Ric}(\bar L,L)=0$, respectively. In $\operatorname{Ric}(\bar L,Z)$ the sphere contractions $\sum_B R(B,\bar L,Z,B)$ are known for tangent $Z$ by pair symmetry and the only nonvanishing null contraction is $-R(L,\bar L,Z,\bar L)/2$ in the stated convention. Only the incoming extreme components need not have been recovered.

## 3. A common comparison chart

On the cone set $E_0=(L+\bar L)/2$ and $N_r=(L-\bar L)/2$. Use the spatial vectors
\[
 B_i=n_i N_r+s^{-1}d_n F(\nabla_q n_i),\qquad
 G_{ij}=n_i n_j+s^{-2}\gamma(\nabla_q n_i,\nabla_q n_j)
\]
and the frame $E_i=\sum_j B_j(G^{-1/2})_{ji}$. Flow along the proper-time timelike geodesics with initial tangent $E_0$, using $\tau\ge0$ for their proper time and parallel transporting the frame. The common coordinates are $x=sn$, $t=s+\tau$. On the initial face at $s>0$ one has
\[
 \partial_t=E_0,\qquad \partial_{x_i}=B_i,\qquad dt=-g(E_0,\cdot).
\]
The second equality uses the $-n_i E_0$ derivative from holding $t$ fixed. The coordinates and frame components therefore agree there. The connection components $\Gamma_{iab}=g(\nabla_{E_i}E_a,E_b)$ agree as well, since $\Gamma_{0ab}=0$ and subtracting an $E_0$ multiple gives a vector tangent to the cone.

Near the tip first flow backwards by proper time $s$ in a local extension. At $t=0$ the position is $(0,x)+O(s^3)$ and the velocity and transported frame equal their constant vertex values up to $O(s^2)$. These estimates have two angular derivatives and loss of one power per radial derivative through two. Indeed rescale the backwards ODE to a unit interval. The velocity and frame equations have the factor $s\Gamma$ with $\Gamma=O(s)$ along the curves. Angular variations in position are $O(s)$ and the differentiated right hand sides satisfy the same bounds by the ODE and bounded Christoffel derivatives. Alternatively differentiate the integral equations for $s,n$ and use the vanishing common Taylor coefficients at $s=0$. Cartesian differentiation is an angular combination of $\partial_s$ and $s^{-1}\partial_n$ on a finite polar atlas. Thus these data are $C^{1,1}$ in $x$, with bounded second derivatives away from zero and continuous first derivatives through zero. The ordinary forward geodesic and frame flows preserve this regularity.

The chart is consequently locally bi-Lipschitz and $C^{1,1}$ at the axis, by the nonsingular limiting Jacobian and the inverse function theorem. Off the axis it is at least $C^3$. Near the vertex its solid cone $|x|<t$ is on the correct side by transversality along $s>0$ and the ordinary local future side at $p$. On any compact annulus one has such a collar by smooth transversality, possibly with smaller width. In the comparison coordinates the metric and the frame coefficients are Lipschitz on compact strips. The geometric connection components are bounded, since the physical frame in the original regular coordinates is $C^{1,1}$. Pulled curvature components and their first derivatives are bounded. These are precisely the coefficient bounds needed in the energy comparison.

## 4. Curvature and transport energies

Here and in §7 use the first metric for the divergence theorem and use orthonormal frame components in both solutions. For fixed last two frame indices $c,d$ regard the curvature differences $F_{ab}=\delta R_{abcd}$ as a two-form in the first frame. Write $Z=(\delta E^\mu_i,\delta\Gamma_{iab},\delta R_{abcd})$ with Euclidean component norm. The differential and contracted vacuum Bianchi equations give
\[
 |dF|+|\nabla^a F_{ab}|\le C|Z|.
\]
Indeed in components they are the alternating and contracted frame derivatives in the first slots plus contractions of $\Gamma$ and curvature. The change of differentiating frame in the second metric is bounded by $|\delta E|$ times its bounded first derivatives of curvature components. The differences of the remaining contractions are bounded by $C|Z|$. Taking covariant derivatives of the first metric's two-form adds only bounded connection multiples of $F$.

The torsion-free and curvature identities, with the sign convention of §2, give
\[
 \partial_t E_i^\mu=-\Gamma_{i0}{}^j E_j^\mu,\qquad
 \partial_t\Gamma_{iab}=R_{0iab}-\Gamma_{i0}{}^j\Gamma_{jab}.
\]
Here $[\partial_t,E_i]=-\nabla_{E_i} E_0$ and the frame is parallel in the $\partial_t$ direction. Thus the corresponding differences have time derivatives bounded by $C|Z|$. Neither equation requires derivatives of the difference of the coordinate metrics.

For each two-form put $Q_{ab}=F_{ac}F_b{}^c-g_{ab}F_{cd}F^{cd}/4$. Its divergence is bounded by $C|Z|^2$ since the derivative terms combine into contractions with $dF$ and $\nabla^a F_{ab}$. Sum the currents $-Q^a{}_b E_0^b$ and add $(|\delta E|^2+|\delta\Gamma|^2) E_0$. The result $J$ is future causal or zero by the electric and magnetic square expression for the two-form energy and cross product for momentum. The flux across spacelike slices of $t$ is comparable to $|Z|^2$ on compact sets and $|\operatorname{div} J|\le C|Z|^2$. On the initial cone the two-form flux vanishes since
\[
 Q(L,E_0)=\tfrac12\sum_A F_{LA}^2+\tfrac18 F_{L\bar L}^2+\tfrac12 F_{12}^2
\]
in an orthonormal cut frame. All these components were recovered in §2, and the transport quantities agree as well.

On a small solid cone remove $|x|<\epsilon$. The added side flux is $O(\epsilon^2)$ by boundedness of all components, including the metric volume density in Cartesian coordinates. Integrate the divergence inequality to any time $t_*$ and pass to zero. If $\mathcal E(t)$ denotes the slice flux, the result is $\mathcal E(t_*)\le C\int_0^{t_*}\mathcal E(t)\,dt$. Gronwall gives equality of all fields and thus of the metrics. Away from the tip extend this equality over each compact time interval $[t_0,t_1]$ in a sufficiently thin strip $0\le\tau<h e^{-K(t-t_0)}$ with data at $t_0$ already agreed. For future causal directions, $d\tau/dt\ge-C\tau$ by Lipschitz dependence of the normalized causal ellipsoids and the orientation of the initial null face. For $K>C$ the upper defining function increases along all such directions there, so the side flux can only leave. The same inequality proves equality in the strip. One can take $t_0$ inside the first solid cone and $t_1$ arbitrarily large but finite.

The resulting collar isometry is $C^{1,1}$ through the axis in the original coordinates. The isometry relation and torsion-free connection equation give a.e.
\[
 \partial_{\alpha\beta}\Psi^\rho
 =\Gamma^\gamma_{\alpha\beta}\partial_\gamma\Psi^\rho-
 \widetilde\Gamma^\rho_{\mu\nu}(\Psi)\partial_\alpha\Psi^\mu\partial_\beta\Psi^\nu .
\]
This is a weak derivative identity with continuous right hand side, hence gives $C^2$ regularity and then $C^7$ by iteration. The same bootstrap applies on the regular faces. At the tip all right hand sides extend continuously from the interior. The interior argument in §7 only needs the $C^4$ metric regularity there. It uses this same calculation with smooth timelike normal charts away from a tip and spacelike initial data on which all differences vanish.


## 5. An open common past collar and uniqueness of marked embeddings

By compactness each parameter annulus has an injective collar after shrinking, since a sequence of coincidences with widths tending to zero would limit to a shared boundary point in a locally injective chart. To make one embedded collar along all $s$, extend the continuous boundary coordinate $s$ to each attached space by Tietze and shrink the local widths until the extension differs by less than one from the collar label. The attached spaces are locally compact second countable Hausdorff and metrizable. Thus labels more than two apart cannot meet or accumulate on the same point. Injectivity and local properness follow by working on overlapping annuli of length six. A continuous positive minorant of the widths is obtained by a locally finite cover. Denote a common width by $\delta(s)$.

On this collar, decreasing $\delta$ if necessary, along future curves
\[
 |ds/dt|\le1+C(s)\tau
\]
for continuous $C(s)\ge1$. On the face the radial unit vector at fixed $t$ is $N_r$ orthogonal to the cuts and $E_0$. The estimate follows by Lipschitz dependence of the normalized velocity ellipsoid. The bound holds a.e. at axis crossings as well by absolute continuity of $s=|x|$. Take positive smooth $f$ on $[0,\infty)$ with $f<\delta/4$ and
\[
 4(1+C) f\le -f'\le1 .
\]
For example let $K(0)=0$, $K'\ge8(1+C)$ smooth and use
$f=e^{-K}\int_s^\infty a(r)\,dr$ for smooth $a>0$, so small on every $[j,j+1]$ as to be bounded there by $2^{-j-6}$ times the minimum of $1,\delta,(1+K')^{-1}$ over $[0,j+1]$. A locally finite partition supplies such minorants. For $z=\tau/f$ and $0<z<1$,
\[
 \frac{dz}{dt}=\frac{1-(1+zf')\,ds/dt}{f}
 \ge z(-f'/f-C)\ge z .
\]
It follows that $O=\{0<z<1\}$ is a past set in either interior. A past arc cannot leave through $z=1$, through infinite $s$ since $t$ decreases, or through $\tau=0$ within the interior by the attached topology. This supplies the first common *open past* collar of the two developments, including an ordinary one-sided neighborhood at every boundary point.

For explicit constructions one may also use this argument to prove global hyperbolicity from the endpoint hypothesis. The continuous graph $z=1/2$ is Cauchy. An inextendible causal curve begins with $z\to0$ and cannot leave the region below the graph without crossing it. Bounded $t$ on its future tail below the graph would give an interior endpoint by bounded speeds on compact sets with $z$ bounded away from zero, as $z$ increases. Unbounded $t$ is excluded by the growth inequality. A return across the graph is impossible by the same monotonicity on $O$ and the past-set property of $O$. The graph is Lipschitz and locally achronal. A $C^1$ variant is to use the graph $z=1$ with $f=f(0)-s$ near zero, keeping $-f'\le1$ and extending the estimates to $z\le5/4$ as in MG. No smoothing is needed for the direct maximality proof. The usual definition of Cauchy here requires unique crossing of every inextendible causal curve.

A $C^1$ interior isometry preserves local timelike geodesics by the characterization as locally proper-time maximizers between close timelike related points. In a convex neighborhood this and the exponential map from a fixed earlier center give local $C^3$ regularity for $C^4$ metrics. The connection equation then gives $C^5$. For a marked isometry extending continuously up to the initial boundary, use instead a nearby **later** timelike center $a$ in the interior at each boundary point $p$. Take small convex neighborhoods in the local extensions at $p$ and its image. By continuity one may choose $a$ and a neighborhood of $p$ with the geodesics from nearby interior points to $a$ entirely inside the source patch and with images in the target convex patch. The future null barrier keeps these geodesics inside the source. There the map is
\[
 \exp_{\Psi(a)}\circ d\Psi_a\circ\exp_a^{-1}.
\]
It extends differentiably at the boundary, and its differential is an isometry by continuity. At every regular point the marking fixes the tangent hyperplane including $L$, hence also the unique other normalized future null normal $\bar L$. At the vertex the marked $e_0+n$ span the tangent space. The differential is therefore the canonical one everywhere. The isometry agrees with the common geodesic collar comparison above.

Moreover any marked embedding has open past image. If a past causal arc had a first exit from it, the initial part would be past-inextendible in the source, hence have a marked past endpoint. Its target limit would then be both that boundary point and an interior exit point in the Hausdorff attached space. This is impossible. Two marked isometries defined on a common open past set agree if their markings agree. Every point in such a set lies on a past-inextendible timelike curve that enters their common collar by the endpoint assumption and remains in the set. The ordinary identity principle for isometries, from equality on an open set and continuation in normal neighborhoods, propagates agreement along the curve. This also applies on intersections of common past sets.

## 6. The largest common open past set and its candidate missing points

For two developments $M_1,M_2$, take the union $U\subset M_1$ of all common open past domains, meaning open past sets containing a marked collar, with marked isometry onto such a past set in $M_2$. The comparison maps agree on intersections by §5. Applying the same argument to their inverses gives injectivity on the union. We get an isometry $\psi:U\to U'\subset M_2$, where both sets are open past sets containing collars. This is the largest such identification.

A corresponding frontier pair means $p\in\partial U$, $p'\in\partial U'$ with $x_j\in U$ tending to $p$ and $\psi(x_j)\to p'$. These are interior frontier points of the two original spacetimes. We show none exist. The following elementary facts will be useful.

1. For any such pair, $I^-(p)\subset U$ and $I^-(p')\subset U'$ by openness of the chronological relation and the past-set properties. Moreover $\psi(I^-(p))=I^-(p')$. Indeed for $y\ll p$ insert $y\ll z\ll p$ and use $z\ll x_j$ eventually. Both arcs are in $U$, hence $\psi(y)\ll\psi(z)\le p'$ by closed causal relation in $M_2$. Use the inverse for the reverse inclusion. Each point has at most one partner since globally hyperbolic manifolds distinguish chronological pasts. Explicitly, equality of chronological pasts and closure of the causal relation imply each point is in the other's causal past.
2. A future timelike curve in $U$ tending to $p$ has image tending to $p'$. Given any neighborhood at $p'$, strong causality gives $y'\ll p'$ so close that $I^+(y')\cap I^-(p')$ lies inside it. Eventually the original curve is to the timelike future of $\psi^{-1}(y')$. Apply the preceding equality.
3. For any $b\in M_1$, the closed set $J^-(b)\setminus U$ is compact. Otherwise take causal arcs from $b$ to points escaping every compact set in it. These arcs stay in $M_1\setminus U$ by the past-set property, and their lengths in an auxiliary complete Riemannian metric tend to infinity. After arclength parametrization on increasing intervals, compact balls and Arzelà–Ascoli give a subsequence converging on compact parameter sets to a past causal curve in the complement. The limit is causal by local closed convex cones, or by closed causal order in arbitrarily small causally convex neighborhoods. It has no interior past endpoint, since the decrease of a local temporal coordinate on any compact chart is bounded below by a positive constant times the parameter change there, first for the unit-speed arcs and then in the limit. It would have to enter the collar at its marked past endpoint. This contradicts staying in the complement. The same holds in $M_2$.
4. If $q\le p$ and $q\notin U$, it is a frontier point with a partner $q'\le p'$. Choose $y_j\ll q$ tending to $q$ and all to the future of some fixed $y\ll q$. Then $y_j\in I^-(p)\subset U$, and their images lie in the compact diamond $J^+(\psi(y))\cap J^-(p')$. A convergent subsequence gives the partner, whose limit cannot lie in $U'$ by continuity of the inverse. The same reasoning works with the roles reversed.

If any corresponding pair exists, minimize the causal order on the compact nonempty $J^-(p)\setminus U$. For example for a countable dense set $a_j$ the lower semicontinuous function $\sum_{j\ge1}2^{-j}\mathbf 1_{\{a_j\ll x\}}$ has a minimum and strictly increases for distinct causally ordered points. Indeed if $x<y$, then $I^-(y)\setminus J^-(x)$ contains a nonempty open set by causality and the closed causal relation. By point 4 the minimizer has a partner, and that partner is also minimal by the inverse argument and uniqueness of partners. Relabel the pair to have
\[
 J^-(p)\setminus U=\{p\},\qquad J^-(p')\setminus U'=\{p'\}.
\]
In particular for any neighborhoods $W,W'$ of these points and $b,b'$ sufficiently close to them,
\[
 J^-(b)\setminus U\subset W,\qquad J^-(b')\setminus U'\subset W'.
\]
For the first inclusion fix a timelike future point $b_0\gg p$ and take $b$ near $p$ with $b\ll b_0$. Failure would give a sequence in the compact $J^-(b_0)\setminus U$ outside $W$, with a limit causally below $p$ by the closed relation. This is impossible. The second inclusion follows in the same way.


## 7. Local vacuum comparison across the minimal pair

Take a short unit timelike geodesic ending at $p$ from its past. Its open part is in $U$. By §6 its image tends to $p'$. It extends as a timelike geodesic there. For a direct check, in a local temporal coordinate $\sigma$ near an endpoint, the normalized causal velocities $dx^\mu/d\sigma$ are bounded. In affine parameter $\lambda$,
\[
 \frac d{d\sigma}\log\left|\frac{d\sigma}{d\lambda}\right|
 =-\Gamma^\sigma_{\mu\nu}\frac{dx^\mu}{d\sigma}\frac{dx^\nu}{d\sigma}
\]
is bounded. Thus the affine speed stays finite and bounded away from zero, the velocity has a limit by the ODE, and the geodesic extends. This observation also shows that any maximally extended timelike geodesic is inextendible as a causal curve at a missing endpoint.

Choose a nearby earlier point $a$ on this geodesic and $a'=\psi(a)$ in matched convex normal neighborhoods. On corresponding neighborhoods of $p,p'$ inside their timelike futures use
\[
 \widehat\psi=\exp_{a'}\circ d\psi_a\circ\exp_a^{-1}.
\]
This is a local diffeomorphism sending $p$ to $p'$. On $U$ in the chosen neighborhood it agrees with $\psi$, since the radial timelike segment to each such point is in $U$. The inverse has the same property on $U'$, hence $\widehat\psi$ matches the two membership conditions locally.

In both normal charts let $t>0$ be proper time from the center, and let the spatial coordinates be local angular coordinates on the unit future timelike hyperboloid, identified by $d\psi_a$. The time slices are spacelike by the Gauss lemma. Take $E_0=\partial_t$ and parallel transport a smooth choice of orthonormal spatial frame along these rays, matched by the initial isometry. All fields in §4 agree on $U$ in the comparison chart. In particular this is a common geodesic gauge, even though no agreement has yet been proved outside $U$. With $C^4$ physical metrics the normal charts and physical frame are $C^3$, the pulled metric has at least two derivatives and the first derivatives of the curvature components are bounded. These are more than the bounds used in §4.

Choose a small relatively compact neighborhood of $p$ in the common chart, contained in a causally convex neighborhood within a convex normal patch of the first metric. Choose $t_0<t(p)$ sufficiently close. The local backward light cones of all points $b$ sufficiently near $p$, down to $t=t_0$, remain in the chart and the convex patch. For example use a small time-spatial cylinder with compact closure and the uniform causal speed bound for $t$. A past curve within this short time range cannot first hit its spatial boundary, and causally convex neighborhoods can be used to exclude re-entry. All initial footprints on $t=t_0$ are in $U$ after shrinking the neighborhood of $b$ about $p$. Otherwise a subsequence of missing points would converge in this compact slice to some $x\notin U$ with $x\le p$, $t(x)<t(p)$, contradicting minimality.

Apply the energy of §4 on each such backward cone of $b$ truncated at any $t_1<t(b)$. The lateral null boundary is the past light cone of $b$, with outward future flux nonnegative. One can see this in the normal patch by the timelike past side of the cone, or by differentiating the squared separation in exponential coordinates. The initial differences vanish on the whole footprint at $t_0$. The same divergence estimate and Gronwall force equality throughout and then at $b$ by continuity. This proves that $\widehat\psi$ is an isometry on a full open neighborhood of $p$. This step compares two existing solutions and imposes no Cauchy existence or loss-of-derivative assumption at the frontier.

Shrink the neighborhoods of agreement to $W,W'=\widehat\psi(W)$. For $b\gg p$ sufficiently close and $b'=\widehat\psi(b)$ we have the final two inclusions of §6. Enlarge the past sets to
\[
 U\cup I^-(b),\qquad U'\cup I^-(b').
\]
The maps $\psi$ and $\widehat\psi$ agree on their overlap there. Each new point $x\in I^-(b)\setminus U$ is joined to $b$ by a timelike segment entirely in the complement of $U$ since $U$ is past. Thus the segment is in $W$, its image is in $I^-(b')$, and the local membership equivalence gives $\widehat\psi(x)\notin U'$. The inverse reasoning gives exactly the new target points. This defines an injective isometry onto the enlarged past set and includes $p$ as an extra point. It contradicts maximality of the union in §6. There are no corresponding frontier pairs.

## 8. Universal extension by union

Take a set of representatives of all marked developments. There is a set because every second countable Hausdorff space injects into the subsets of the integers via its basis, and one may consider all topologies, atlases, metrics and markings on subsets of this fixed set. Identify any two members on the largest common past set of §6 and identify their attached marked cones. This is an equivalence relation. For transitivity compose the comparisons on the intersection of their images in the intermediate member. The induced domains in the two other members are open past sets containing common collars, so their isometry is included in the maximal pairwise comparison. No distinct points of a single member are identified.

In the quotient topology every attached member is open and embeds homeomorphically. Indeed each pairwise overlap is open also at the cone by the collar property, and the identifications there are homeomorphisms. The saturation of an open subset is therefore open in every member. The quotient is Hausdorff. Two points represented in a single member can be separated there. If interior points in two distinct members could not be separated, shrinking neighborhoods in those two members would produce corresponding sequences in their common overlap, by transitivity. Either their limits are identified in the open overlap or they give the impossible corresponding frontier pair of §7. Any point on the common cone can be represented in the member of the other point.

The interior is connected, inherits vacuum local charts and the prescribed regularity, and has the usual cone neighborhoods from any fixed member. All members are past sets in the union. For a past arc starting in one member, subdivide the compact parameter interval into finitely many subarcs lying in individual open members. At each step the intersection with the starting member is past in the new member. Induction keeps the arc in the starting member. Thus every past-inextendible causal curve has a marked past endpoint by using the member in which it starts.

For second countability fix one reference interior $D$. Any interior point $x$ belongs to a member $M$, and a maximally past extended timelike geodesic of $M$ from $x$ enters $D$ since its past endpoint is on the cone and $D$ is an open neighborhood of that cone when attached. Here we used the endpoint observation in §7. Consider the open set of initial future timelike vectors in $TD$ and positive times for which the geodesic in the union exists to that time. Its domain is open by the local geodesic ODE and finite covering of every compact solution segment by charts. The map taking a vector and a time to its final base point is onto by the preceding observation. It is open because at fixed time the geodesic flow on the tangent bundle is a local diffeomorphism with inverse given by negative time, and the bundle projection is open. The domain is second countable, hence so is the image. The attached union is second countable by adding the open attached reference member.

Finally the Cauchy hypersurface of $D$ is Cauchy in the union. Every inextendible causal curve enters $D$ near its marked past endpoint. Its connected part there is inextendible in $D$, since an interior continuation at an exit would contradict openness and uniqueness of limits in the Hausdorff union. This part meets the reference Cauchy hypersurface exactly once, and the past-set property of $D$ forbids re-entry. Thus the union is globally hyperbolic and belongs to the same class. It is universal by construction. Uniqueness of all embeddings was proved in §5. Applying it to the two compositions of embeddings between universal objects proves marked isometric uniqueness.

## 9. Relation to the manuscript proof

The local comparison and graph argument of maximal.tex agree with §§2–5. The two-form coefficient $1/8$ for $F_{L\bar L}^2$ is correct for $g(L,\bar L)=-2$. For the manuscript route via Chruściel, Theorem 1.1 and Proposition 3.2 apply at integer index six with a $C^7$ graph in the $C^6$ collar. The pullbacks are then $H^6_{\rm loc}\times H^5_{\rm loc}$, the compatibility requirement for the embedding on p. 4. The precise statement of Proposition 3.2 requires an existing isometric globally hyperbolic neighborhood with a Cauchy surface whose image is acausal. This is supplied by the common collar of the second graph. The proof of Theorem 1.1, §3.2, addresses the assumptions H2 and A1–A3 there. The few issues below are clarifications, not an identified counterexample.

* Specify that marked embeddings extend continuously to the same attached boundary. The argument of §5 then proves the identity on the canonical collar used for uniqueness of the universal object.
* When attaching the old past to the entire future of the first spacelike graph in the full spacelike maximal development, use the original neighborhoods at the cone. Distinct cone and new interior points remain separated. A new point is strictly to the future of the graph, and a sufficiently small collar lies in its chronological past side, disjoint from that future. Old points already have Hausdorff separation. This supplies the topological step when reattaching.
* The graph defining function $t-s-f(s)$ is $C^1$ near the axis because $f=f(0)-s$ there, although $z$ by itself need not be $C^1$. Causal inequalities for $z$ only require absolute continuity. In the smoothed graph comparison, its timelike differential throughout $3/4\le z\le5/4$ follows from $1-(1+f')\,ds/dt\ge -f'-C\tau>0$ there, and not merely the derivative bound for $z$ on its level $1$.
* The strongest conclusion needed for VC follows already from the direct theorem in §§1–8. The proof uses only an existing classical member and local curvature comparison. It avoids having to choose among smoothness, Sobolev compatibility of arbitrary adapted spacelike slices, or differentiability assumptions in external abstract global uniqueness theorems.

Sources checked in full at the points used include Sbierski arXiv:1309.7591, especially Theorems 3.4, 3.6 and 3.13, Proposition 3.7 and Lemmas 3.8–3.11, and Chruściel arXiv:1112.5779v2 pp. 2–5, 11–13 and 19–21. The comparison with the null transport constraints is as in GC-005 and the independent audit of the bridge. The derivation here gives its own minimal-pair, curvature and countability arguments. It does not invoke an extension of Sbierski's smooth theorem to finite differentiability as a black box.

