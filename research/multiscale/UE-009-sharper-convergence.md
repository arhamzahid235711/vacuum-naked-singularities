# UE-009. Improved ray and angular convergence from the first Bianchi row

**Status.** Additional implication of UE-001–006, independent of the continuation argument. Use the natural marking, the larger-ball construction and the controlled completion (F) of MS-4F, or the regular longer variant of UE-006. The result is about the **same** repaired metrics and reference cone under these hypotheses. The input smallness can be tightened before choosing the family. Constants below are uniform in the repair radius. This strengthening is unnecessary for the original $p<6$ assertion.

## Statement

Fix $0<d<1/6$. For sufficiently small data depending on $d$ the marked affine shear converges in
\[
 \sup_{\xi\in\mathbb S^2}\|\Delta S(\cdot,\xi)\|_{L^p(0,\infty)}
        \longrightarrow 0,\qquad 1\le p<1/d.
\]
In particular any *preassigned finite* $p$ can be covered, with a corresponding smallness threshold. The comparison involves exactly the same affine parameters at the vertices and the same direction labels on each cone. There is no reparametrization to align a rough cut separately on each ray.

For a joint statement compactify only the **data parameter** by $\tau=\lambda/(1+\lambda)$. In the following norms $S$ and $\phi'$ denote the original affine shear and derivative composed with this change, not multiplied by a new Jacobian. All quantities extend across $\tau=1$ by the explicit tail formulas. Write
\[
   D_{\rm cut}=(c,\gamma/\lambda^2,\phi/\lambda),\qquad Q=\phi'.
\]
Then on $[0,1]\times\mathbb S^2$ one has strong convergence
\[
 \begin{array}{ll}
 \Delta S\to0 \text{ in } W^{s,p},\quad
 \Delta D_{\rm cut}\to0 \text{ in } W^{1+s,p},
   & 1\le p<1/d,\quad 0\le s<1/p-d,\\[2mm]
 \Delta Q\to0 \text{ in } W^{1+s,p},
   & 1\le p<1/(2d),\quad 0\le s<1/p-2d .
 \end{array}                                                    \tag{1}
\]
Here $W^{s,p}$ for $0<s<1$ uses the Slobodeckij integral, and $s=0$ means $L^p$. For $S$, and for the first derivatives of $D_{\rm cut},Q$, there is also strong convergence in $C^\beta_\xi W^{s,p}_\tau$ whenever $s+\beta$ lies strictly below the respective bound for $s$, with $\beta\ge0$. The normalized cut data themselves converge in joint $C^{0,\alpha}$ for $\alpha<1-d$, and the affine area derivative in joint $C^{0,\alpha}$ for $\alpha<1-2d$. For instance after a fixed decrease in the threshold the repaired metrics on the marked cone converge jointly in $H^{3/2-\eta}$ and their shear in $H^{1/2-\eta}$, for any preassigned $0<\eta<1/2$. This gives fractional angular regularity even for a direction-dependent shift of the singular affine value. No assertion of convergence in the endpoint spaces, or uniformly in the shear, follows.

## 1. Improving the conormal power on a whole range of shells

Work in the past evolution of UE-002 with **physical** $v>0$, $\zeta=u/v$, $w=|\zeta|$, and use $t=\log v$ only as a characteristic clock. Denote by $e$ the common small bound of the improved scale-invariant norms there, increased by a fixed constant to include the first interval of the regular launch. It tends to zero with the input smallness. The frame and spin conventions are MS-2a, with $m=e_1+i e_2$. Use
\[
   \mathscr L=v L
       =\partial_t+v b^A\partial_A+
                        (v a/u-1)\zeta\partial_\zeta,\qquad
   \mathscr D=(\partial_t,\zeta\partial_\zeta,\nabla^q).
\]
Here $\partial_t$ is at fixed $\zeta$ and the angular derivatives on spin components use the fixed round connection on their bundles. The latter is available because every frame transition is the same round rotation as at launch, also after the null rotation (G7). In a local frame one may equivalently add the corresponding bounded angular zeroth-order matrices. This prevents any multiplicative change of norm at a patch boundary over many doublings. On a unit rescaled shell $\mathscr D$ is equivalent to the conormal family $D$ used earlier since $\partial_t=v\partial_v|_u+u\partial_u$. Put $A_0^*=v^2 W_0$. The exact equation (F1) gives
\[
 \mathscr L A_0^*
    =[2+v(4A_L-C_m)]A_0^*
       +v^3\{mW_1+(4B_L-2A_m)W_1-3B_m W_2\}.                 \tag{2}
\]
The changes from the fixed round covariant angular convention are lower-order terms from $v b$ times the fixed rotation on the left, and the corresponding angular connection acting on $W_1$ on the right. The physical coefficient $C_m$ is $1/(v-u)$ plus an $O(e/v)$ regular deviation. The coefficient $A_L$ is $O(e/v)$. In particular the order-one homogeneous growth rate in (2) is
\[
                 2-(1-\zeta)^{-1}=1+O(w).
\]
Every positive-order conormal derivative of that model coefficient is $O(w)$ on $0<w\le1/10$. All derivatives through order 130 of $v b,v a/u$ and of the homogeneous coefficient deviation, in the above conormal norms, are bounded pointwise by $Ce$. This follows directly from the old lower bounds through 151. The inhomogeneous term and its derivatives through 130 are bounded by $C e w^{-1/3}$. In detail $v m$ is conormal with bounded coefficients, $v^2W_1,v^2W_2$ have weight $w^{1/6}$, $vB_L,vA_m$ are bounded, and $v B_m$ has weight $w^{1/6}$. The extra differentiations are within the reserve.

For $X$ the sum of pointwise norms of all $\mathscr D$ derivatives through 130 of $A_0^*$, commute (2) and use the metric angular connection for the norms. Commutators with $v b$ and $v a/u$ are bounded by $Ce X$. No derivative falls on a constant drift coefficient, and a round curvature commutator carries $v b$. Thus along any $\mathscr L$ characteristic inside this band,
\[
   \frac{dX}{dt}\le (1+Cw+Ce) X+C e w^{-1/3},\qquad
   \frac{d\log w}{dt}=-1+O(e).                                \tag{3}
\]
The first inequality can also be taken in the upper Dini sense where a component vanishes. The coefficient of $X$ in the absence of error is one, since the constant multiple of each commuted unknown is the same diagonal scalar in (2).

For an endpoint with $0<w\le1/10$, trace backwards to $w=1/10$ or $v=V_i$ of UE-001, whichever occurs first. Along the path every $V=v$ is on the known annular side. At either starting point $X\le C e$ by regular-band control or by ordinary smooth launch on the rescaled first patch, **including** an initial $w$ much smaller than $1/10$. Increase $C$ in (3) and suppose $Ce<1/4$. With $\sigma\ge0$ backward log time and $T$ the total backward time,
\[
 w(t-\sigma)\ge w(t)e^{(1-Ce)\sigma},\qquad
 T\le \frac{\log((1/10)/w(t))}{1-Ce},\qquad
 \int_0^T w(t-\sigma)\,d\sigma\le\frac{1/10}{1-Ce}.
\]
The integral of the $O(w)$ growth error therefore costs a fixed factor. Variation of constants gives
\[
 \begin{split}
 X(t)&\le C e e^{(1+Ce)T}
     +C e w(t)^{-1/3}
          \int_0^T e^{(1+Ce-(1-Ce)/3)\sigma}\,d\sigma\\
     &\le C e\,w(t)^{-(1+Ce)/(1-Ce)}.                           \tag{4}
 \end{split}
\]
In the exponent of the second term the one-third power cancels exactly after inserting the bound on $T$. This is the point at which a crude bound on the homogeneous coefficient over all shells would lose a fixed power. The exponent in (4) tends to one with $e$.

Choose $e$ sufficiently small that $(1+Ce)/(1-Ce)\le 1+d/2$. Write $n_*=v n+I/(1-\zeta)$. The Riccati equation at fixed $(v,\omega)$ gives
\[
 \big|\mathscr D^{\le 129}\partial_\zeta n_*\big|
       \le C e\big(w^{-1-d/2}+w^{-1/3}\big).
\]
Here the frame curvature term uses (4), and $n^2$ after subtraction of its model uses the original conormal bounds. At fixed $(t,\zeta)$, $\partial_t$ commutes with $\partial_\zeta$ and $[\zeta\partial_\zeta,\partial_\zeta]=-\partial_\zeta$, so this also controls $\partial_\zeta\mathscr D^{\le129} n_*$. Integrate on the same half-band from the fixed regular cut $\zeta=\pm1/10$. We get
\[
  |\mathscr D^{\le129}n_*|
      \le C e(1+|\log w|)w^{-d/2}
      \le C_d e w^{-d}.                                       \tag{5}
\]
This step requires no comparison of the two shear traces at $\zeta=0$. On the small fixed initial patch and away from the band the same weaker estimate holds by ordinary bounds. All constants are independent of the lower radius and of the number of doublings.


## 2. Conversion to the true affine geodesic family

From now on work on the fixed compact comparison range of UE-005, and write $w$ equivalently as $|u|$ there. Enlarging the nonsingular part if necessary, (4)–(5) and (G2) imply on the product band of (M1)
\[
 \begin{split}
 \|g_j-g_{\rm flat}\|_{C^{110}_{v,\omega}}&\le C e,\\
 \|\partial_u(g_j-g_{\rm flat})\|_{C^{109}_{v,\omega}}
   +\|\Gamma_j^{\rm coord}-\Gamma_{\rm flat}^{\rm coord}
                                          \|_{C^{108}_{v,\omega}}
       &\le C_d e |u|^{-d},\\
 \|\partial_u^2(g_j-g_{\rm flat})\|_{C^{106}_{v,\omega}}
       &\le C_d e |u|^{-1-d}.                                  \tag{6}
 \end{split}
\]
Indeed the inverse metric is algebraic in the frame. Its first $u$ derivative involves $n,h$ and bounded regular fields by (G2). The second involves $Nn$, controlled by (4), along with $Nh$ and products of at most two earlier singular factors. The old bounds for $W_1,W_2$ in the $Nh$ equations suffice even without improving those components. The same bounds hold for the limiting metric off zero by UE-004. Ordinary convergence on $|u|\ge\eta$ and deletion of $|u|<\eta$ show that the Christoffel convergence (M1) now holds for every $1\le p<1/d$, with deletion cost $C_{p,d}e\,\eta^{1/p-d}$.

Use the true geodesics from the regular vertices of UE-005, and the affine and direction labels $(\lambda,\xi)$ there. For the estimates inside the band use $u$ as the independent variable, writing $\Lambda_j(u,\xi)$ for the affine clock and $X_j=(u,v_j,\omega_j)$. The uniform bounds on $\Lambda_j',\partial_u X_j$, their angular derivatives through 92 and their deviations from the flat values follow from (M2). The prime here denotes $\partial_u$. In particular $-2\le\Lambda_j'\le-1/2$, and
\[
 \big\|\partial_u^2 X_j,\partial_u^2\Lambda_j\big\|_{C^4_\xi}
                                      \le C_d e |u|^{-d}.          \tag{7}
\]
The flat reference geodesics in the polar chart have constant $v,\omega$ and $\Lambda'=-1$. The pure flat acceleration is zero, so (7) follows by subtracting this system and using (6). The necessary smallness of the variations from their flat values follows from the regular first segment and the old $L^1$ majorant, or from Gronwall with (6). These bounds permit the same markings as in (M3), including the fixed angular diffeomorphism of the natural reference gauge.

Let $\lambda_{F,j}(\xi)=\Lambda_j(0,\xi)$, and let $u_j(\lambda,\xi)$ be the inverse. The cut functions have a common Lipschitz bound and converge uniformly, with high angular derivatives, to the reference cut function by (M2). Put $r_j=|\lambda-\lambda_{F,j}(\xi)|$. Then
\[
 |u_j|\asymp r_j,\qquad |D u_j|\le C,\qquad
 |D^2u_j|\le C_d e\,r_j^{-d},                                    \tag{8}
\]
where $D$ now denotes ordinary first derivatives in $(\lambda,\xi)$ in fixed product charts. The derivative estimates follow by differentiating $\Lambda_j(u_j,\xi)=\lambda$ and using (7). In particular the bound on the angular derivative of $u_j$ is uniform even at the moving cut.

The metric on the cuts at fixed $u$ is
\[
 \widetilde\gamma_{j,AB}
       =g_{j,\mu\nu}(X_j)\partial_A X_j^\mu\partial_B X_j^\nu .
\]
It is also the metric of the affine cuts after composition with $u_j$ by (M3). Indeed changes in the variation fields parallel to the generator have zero pairing with all the cut variations. With $\widetilde\gamma_{\rm flat}=(1-u)^2q$ write $\Delta_* \widetilde\gamma_j=\widetilde\gamma_j-\widetilde\gamma_{\rm flat}$. On this fixed band (6)–(7) give
\[
 \|\Delta_* \widetilde\gamma_j\|_{C^3_\xi}
      + |u|^d\|\partial_u\Delta_* \widetilde\gamma_j\|_{C^3_\xi}
      + |u|^{1+d}\|\partial_u^2\Delta_* \widetilde\gamma_j\|_{C^3_\xi}
          \le C_d e.                                           \tag{9}
\]
The second derivatives of the angular variations in (9) are angular derivatives of the accelerations in (7). No third transverse derivative of the metric is used. The induced angular matrices have eigenvalues bounded above and below on this interval. Hence (9) holds also for their determinant-normalized versions, with the flat value $q$.

Write a tilde on marked quantities to indicate evaluation at $\lambda=\Lambda_j(u,\xi)$. Then
\[
 \widetilde S_j=\frac{1}{2\Lambda_j'}\widetilde c_j^{-1}
                                     \partial_u\widetilde c_j,
 \quad
 \|\widetilde S_j\|_{C^2_\xi}\le C_d e |u|^{-d},\qquad
 \|\partial_u\widetilde S_j\|_{C^1_\xi}
                         \le C_d e |u|^{-1-d}.                 \tag{10}
\]
In particular at fixed affine cuts
\[
 |S_j|\le C_d e r_j^{-d},\qquad
 |D S_j|\le C_d e r_j^{-1-d}.
\]
The stronger estimate on $\partial_\xi\widetilde S_j$ in (10) is used before changing clocks. The area derivative obeys
\[
 \partial_u\widetilde Q_j
   =-\tfrac12\Lambda'_j\,\operatorname{tr}(\widetilde S_j^2)
                                                    \widetilde\phi_j .
\]
The right side and its first two fixed-$u$ angular derivatives are $O_d(e^2 |u|^{-2d})$ by (7), (9)–(10). At the starting regular cut $\widetilde Q_j-1$ is $O(e^2)$ through two angular derivatives by affine Raychaudhuri and the regular Jacobi estimates from the vertex. Integration in $u$ therefore bounds $\widetilde Q_j-1$ through two angular derivatives by $C_d e^2$. One further $u$ derivative of the right side costs at most $C_d e^2|u|^{-1-2d}$ by (7), (9)–(10). After using (8), the estimates on the moving affine cuts are
\[
 \begin{split}
 |D(D_{{\rm cut},j}-D_{{\rm cut},{\rm flat}})|+
        r_j|D^2(D_{{\rm cut},j}-D_{{\rm cut},{\rm flat}})|
                                      &\le C_d e r_j^{-d},\\
 |D Q_j|+r_j|D^2 Q_j|                 &\le C_d e^2 r_j^{-2d}.
 \end{split}                                                     \tag{11}
\]
For instance the largest inverse-clock second derivative in the second row costs at most $C_d e^3 r_j^{-3d}$ before the factor $r_j$, allowed since $d<1$. The flat values of $(c,\gamma/\lambda^2,\phi/\lambda)$ equal $(q,q,1)$, and all of them have bounded fixed-coordinate derivatives.

The same estimates hold for the reference by smooth convergence on each side. For the first-derivative regularity of the limit one can use the trace argument of UE-005, or pass to the strong $L^p$ limits of first derivatives below in distributions. Only the moving fronts require these estimates. On the initial regular segment the Jacobi expression for $\lambda^{-1}J_A$ in UE-005 and its derivatives gives smooth uniform normalized bounds through order three and convergence up to $\lambda=0$. One way to see these derivative bounds is to write $\lambda^{-1}J_A=\int_0^1 J_A'(\lambda z)\,dz$ in parallel frames and differentiate the regular segment ODEs. On the fixed regular transition ordinary convergence holds with more than these orders. On the terminal interval the affine shear is exactly zero and $\phi_j/\lambda=A_j+B_j(1-\tau)/\tau$, $Q_j=A_j$, $c_j=c_{\infty,j}$ in the compactified label. Thus all relevant fields converge smoothly through the indicated few orders near $\tau=1$. In particular the endpoint compactification introduces no loss. Estimates (10)–(11) apply on the compactified cylinder with $r_j$ replaced by distance in the $\tau$ coordinate to $\tau_{F,j}(\xi)=\lambda_{F,j}(\xi)/(1+\lambda_{F,j}(\xi))$, with comparable constants on the band.


## 3. Strong convergence with moving rough cuts

For any of $S_j$, a first derivative of $D_{{\rm cut},j}$, or a first derivative of $Q_j$, write $F_j$ for its components localized on a fixed compact angular patch. Write $b=d,d,2d$ respectively. The preceding estimates have the form
\[
 |F_j|\le C r_j^{-b},\qquad |\nabla F_j|\le C r_j^{-1-b}
\]
on the entire compactified cylinder away from its moving graph, enlarging the constant on the regular region. The limits satisfy the same bounds with the limiting graph. Ordinary convergence holds uniformly on each fixed complement $r\ge\eta>0$ by the classical segment comparisons and the convergence of the angular and affine maps. The strip $r<\eta$ is contained for late $j$ in the strip $r_j<2\eta$. At every fixed angle its $L^p_\tau$ norm costs at most $C\eta^{1/p-b}$ for $p b<1$. This proves
\[
 \delta_j=\sup_\xi\|F_j-F\|_{L^p_\tau}\longrightarrow0 .
\]
For shear the same estimate holds before compactification because its support has fixed finite affine length. In particular this proves the asserted improvement over $p<6$. The limits of the first derivatives are distributional first derivatives by uniform convergence of the underlying fields.

Let $h$ be a small displacement in $\tau$ and the angular chart, restricted to pairs inside the coordinate domain. Use cutoffs supported in a slightly larger chart. For each fixed starting angle, on $r_j\le C_1 |h|$ the translated point also has distance at most $C_2|h|$ from the graph by its uniform Lipschitz bound. Both evaluations have $L^p_\tau$ cost at most $C|h|^{1/p-b}$ there. On $r_j>C_1|h|$, with $C_1$ sufficiently large, the segment to the translated point stays at distance at least $r_j/2$. Hence the power bound on $\nabla F_j$ gives
\[
 |h|^p\int_{C_1|h|}^{1} r^{-p(1+b)}\,dr
                         \le C |h|^{1-pb}
\]
for the $p$th power of the remaining difference norm. This proves the same translation modulus $C|h|^{\sigma}$, $\sigma=1/p-b$, for every $F_j$ and $F$. For $0<\sigma'<\sigma$ the modulus of the difference is bounded by
\[
 C\min(\delta_j,|h|^\sigma)
       \le C\delta_j^{1-\sigma'/\sigma}|h|^{\sigma'}.
\]
The multidimensional Slobodeckij integral in these charts converges to zero at every $s<\sigma'$. The product of a purely angular and a purely radial difference operator obeys the same estimate with $|h|^{\sigma'}$ replaced by the minimum of the two displacement lengths raised to $\sigma'$, by the triangle inequality in either order. In particular it is bounded by the product of the angular length to power $\beta$ and the radial length to power $\sigma'-\beta$ for $0\le\beta<\sigma'$. Integrating the radial Slobodeckij seminorm and using the purely angular modulus for the undifferentiated radial norm gives the asserted $C^\beta_\xi W^{s,p}_\tau$ convergence whenever $s+\beta<\sigma'$. One uses the uniform $L^p$ bound and ordinary angular modulus if $s=0$. Summing the finite atlas proves (1).

Finally in the $(u,\xi)$ parametrization the angular Lipschitz constants of the normalized data and $\widetilde Q_j$ are uniformly bounded by (9) and the fixed-$u$ Raychaudhuri integral. In $u$ their moduli are $C |h|^{1-d}$ and $C |h|^{1-2d}$ respectively by integration on both sides. The change to $(\lambda,\xi)$ on this band is uniformly Lipschitz in both directions by (8). This gives the same joint moduli, including at the moving cut. Uniform convergence and interpolation now give the stated joint Hölder convergence. This completes the additional implication.

**Scope.** The constants in (4) and smallness choices are fixed before sending the filling radius to zero. There is no claim that the whole collection of arbitrary finite $p$ estimates holds for one fixed nonzero data size. The present note is separate from the integrated theorem and is not an input to it.

