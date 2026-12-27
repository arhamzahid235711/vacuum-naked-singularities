# MS-2a–c. A conformal current with a one-sided correction

These calculations concern the central step of the multiscale program. The algebra is independent of a nonlinear continuation result. In particular the later use of an estimated connection norm is not automatic. Sign conventions for curvature are the ones in JT.

## MS-2a. Null pair equations and the offending term

Work on a simply connected angular patch of a smooth vacuum region with affine null gradient $N=-2\nabla v=\partial_u$, and a null tetrad $(N,L,m,\bar m)$, $g(N,L)=-2$, $m=e_1+i e_2$ with $e_1,e_2$ real orthonormal. Use a parallel tetrad along $N$. On $u=0$ let $L$ be the null generator and $e_a$ tangent to the cuts by $v$. The horizontal planes need not be integrable elsewhere. Use angles constant on $N$. Thus
\[
 L=\partial_v+b^A\partial_A+a\partial_u,\qquad
 m=E^A\partial_A+c\partial_u,\qquad a(0)=c(0)=0.
\]
Take a spin dyad $p,q$ with $N=p\bar p,\ L=q\bar q,\ m=p\bar q$, so $\epsilon(p,q)=1$ in the alternating spin form and $g=-2\epsilon\bar\epsilon$. This is simply the two-dimensional complex matrix representation of the local Lorentz frame. Write
\[
 D_Xp=A_X p+B_X q,\qquad D_Xq=C_X p-A_X q .
\]
All three coefficients vanish on $N$. Complexify the real connection equations linearly. Then $B_X=\frac12 g(\nabla_X N,m)$ and $C_X=\frac12g(\nabla_X L,\bar m)$. For real $X$, write $h_X$ for the coefficient of $N$ in $\nabla_XN$. The screen component of $\nabla_X m$ is $-i g(\nabla_Xe_1,e_2)m$. Thus $2A_X=h_X-i g(\nabla_Xe_1,e_2)$, and then use complex-linear extension in $X$. Define $n_{ij}=g(\nabla_{e_i}N,e_j)$, $l_{ij}=g(\nabla_{e_i}L,e_j)$. In particular $n$ is symmetric, $B_m$ and $C_{\bar m}$ encode the respective symmetric trace-free parts and $B_{\bar m}=\operatorname{tr}n/2$.

Take the Weyl spinor $\Psi$ normalized by $2\Psi(p^4)=R_{mNmN}$. In index notation the Weyl tensor is the sum of $2\Psi_{ABCD}\bar\epsilon_{A'B'}\bar\epsilon_{C'D'}$ and its conjugate. This formula follows by splitting each alternating vector-index pair into the two symmetric spin representations. Trace-freeness and the algebraic Bianchi identity make the pure blocks totally symmetric and set the mixed block to zero. Contracting $\nabla^\mu R_{\mu\nu\lambda\kappa}=0$ with the alternating form on the last two primed indices kills the conjugate block and gives $\nabla^{AA'}\Psi_{ABCD}=0$. Set $W_h=\Psi(p^{4-h}q^h)$, $0\le h\le4$, with dummy entries outside this range zero. Put
\[
 T_{X,h}=(4-2h)A_XW_h+(4-h)B_XW_{h+1}+hC_XW_{h-1}.
\]
The eight complex equations are, for $0\le h\le3$,
\[
 L W_h-m W_{h+1}=T_{L,h}-T_{m,h+1},\qquad
 N W_{h+1}-\bar m W_h=-T_{\bar m,h}.                 \tag{1}
\]
Indeed $(D_X\Psi)_h=XW_h-T_{X,h}$. With the remaining three unprimed slots fixed, contraction in the first index says that the two choices $D_{q\bar z}\Psi(p,\cdot)$ and $D_{p\bar z}\Psi(q,\cdot)$ agree for $\bar z=\bar q,\bar p$. This gives (1). In the first equation the term $C_L W_0$ at $h=1$ has a coefficient vanishing at $u=0$ since the outgoing generator is pregeodesic. In the second equation at $h=1$ there is the unweighted term $-C_{\bar m}W_0$.

Parallel transport and the gradient property give
\[
 N B_m=-W_0-(\operatorname{tr}n)B_m,\qquad
 -C_{\bar m}W_0=N P-(N C_{\bar m})B_m+(\operatorname{tr}n)P,
 \qquad P=C_{\bar m}B_m .                            \tag{2}
\]
For the first equality, $\nabla_N\nabla_mN=R(N,m)N-\nabla_{\nabla_mN}N$. Thus one obtains $-\frac12 R_{mNmN}-\frac12 n^2(m,m)$, and the trace-free square identity gives (2). Also
\[
 N C_{\bar m}=-\tfrac12\sum_i n(\bar m,e_i)l(e_i,\bar m),           \tag{3}
\]
since $R_{\bar m L N\bar m}=0$ by the spinor formula, and the $N$ component of $\nabla_{\bar m}N$ differentiates a parallel field.

Use $W_2-P$ in the two equations of **pair $h=1$ alone**. The second now has no $W_0$ by (2). The first has the additional source $mP$, and no $LP$. Leave the variables and equations in pairs $0,2,3$ unchanged. This matters because high $L$ derivatives of $P$ would require estimates additional to the angular estimates. The energy currents of (1) are first-order pairwise currents. They can use different representatives in different pairs. The price is an algebraic discrepancy in the sum of lower order terms and in the resulting quadratic form. There is no extra integration by parts differentiated across two different pairs.

## MS-2b. Flat conformal flux and its local modification

In Minkowski coordinates put $u=(t-r)/2$, $v=(t+r)/2$, $r=v-u$. Use $L=\partial_v$, $N=\partial_u$, $m=r^{-1}m_{\mathbb S^2}$. Set $T=N+L$, $K=u^2N+v^2 L$. The rank four real symmetric spinor product $Q=\Psi\bar\Psi$ in vector index notation is trace free and divergence free on solutions by the product rule. Since $\mathcal L_K g$ is proportional to $g$ and $T$ is constant, the vector with lowered form $-2Q(\cdot,T,T,K)$ is divergence free. Its decomposition is
\[
 J=\sum_{h=0}^3 k_h J_h,\quad
 (k_0,k_1,k_2,k_3)=(u^2,\,2u^2+v^2,\,u^2+2v^2,\,v^2),
\quad
 J_h=|W_h|^2 L+|W_{h+1}|^2N
             -2\operatorname{Re}(\bar W_h W_{h+1}m).
                                                        \tag{4}
\]
Indeed pairing the lowered form with $N$ and $L$ gives the first two squared terms and pairing with $m$ gives $-2 W_h\bar W_{h+1}$ in each summand. The ordering of the three remaining spin entries accounts for the coefficients. Each $J_h$ is future null or zero. Contracting the two equations of (1) with $2\bar W_h,2\bar W_{h+1}$, then taking real parts, gives exactly the derivative terms in $\operatorname{div}J_h$.

Use a fixed smooth cutoff supported in $|u|<v/3$ and equal to one in $|u|<v/5$. For $3/4<p<1$ or more generally $1/2<p<1$ replace $k_0$ by $k_{0,p}=u^2+\mathrm{cutoff}\,v^2(|u/v|^{2p}-(u/v)^2)$ and leave the other weights unchanged. Let $J_p$ be this modified current. On spacelike slices $t=\mathrm{constant}>0$ the density $J_p t$ controls $v^2\left(|u/v|^{2p}|W_0|^2+\sum_{h=1}^4 |W_h|^2\right)$ in the cutoff region, in both directions up to numerical constants. On all of Minkowski space with $t>0$,
\[
 |\mathrm{div}J_p|\le C(1-p)(J_p t)/t                            \tag{5}
\]
for $p$ in any fixed $[p_*,1)$ with $p_*>1/2$. The apparent singularity at $r=0$ disappears by the unmodified tensor formula.

Here are details needed for (5). In the flat parallel polar frame $A_L=B_L=C_L=0$, $B_{\bar m}=-1/r$, $C_m=1/r$, $B_m=C_{\bar m}=0$, $\mathrm{div} L=2/r$ and $\mathrm{div} N=-2/r$. The angular spin terms cancel the angular divergence term in $J_0$. This can be checked at any point by choosing a spherical frame normal at the point, leaving the invariant real vector $J_0$ unchanged. Thus $\mathrm{div} J_0=6 |W_1|^2/r$, since $L W_0$ has $-W_0/r$ and $N W_1$ has $4W_1/r$. For $D=k_{0,p}-u^2$ supported where $t,r,v$ are comparable, $|D|\le C(1-p)v^2$ and $|ND|\le C(1-p)v$ by the boundedness of $|u/v|^{2p_*-1}|\log|u/v||$. At fixed $u$ the derivative $LD$ is bounded by $C(1-p) k_{0,p}/v$ through direct differentiation, including the cutoff transition. Apply the product rule to $D J_0$. This proves (5). The differentiated coefficient is continuous at $u=0$.


For nonlinear estimates use a different modification, in order to bound a square of a singular coefficient in $L^2$. Fix $p=2/3$, set $w=|u|/v$ and take
\[
 k_{0,*}=u^2+\mu v^2 w^{2p}\chi(w),                                  \tag{6}
\]
where $\chi$ is one on $[0,1/16]$ and zero above $1/8$, with $0\le\chi\le1$. For a sufficiently small universal $\mu>0$ the same computation yields
\[
 \operatorname{div} J_*\le \tfrac{7}{8}(J_*t)/t .
\]
In fact $|ND|+6|D|/r\le C\mu v$ on this support. In $LD$, the derivative of $\chi$ costs $C\mu v$ where $|u|\ge v/16$, absorbed using the $u^2$ term. The remaining term is $2(1-p)D/v$ and its cost relative to $(J_*t)/t$ is at most $\frac23(1+1/8)=3/4$. Thus it is possible to use the lower exponent and retain a positive margin in the normalized inequality $\operatorname{div}(t^{-1}J_*)\le -(J_*t)/(8t^2)$.

The weights in (6) afford a second useful bound. If $\||u|^p X\|_{L^2(|u|\le1)}\le e$, then $|\int_{\pm1}^u X(s)\,ds|\le C e |u|^{-1/6}$ on the corresponding half interval by Cauchy–Schwarz. Values on the positive side need control from its own endpoint or another transport argument. The estimate does **not** justify integration of $X$ across zero. In particular the first and third powers of a primitive with this bound are locally integrable, and its square lies in $L^2$.


## MS-2c. The algebra of conormal commutation

Work on a fixed rescaled annulus $1/2<v<4,\ |u|<v/3$. Use abstract dyads with the same matrix entries as the Minkowski polar frame, thus identifying the five complex components of curvature and the eight components of the first-order operator with their model bundles. This is a fibrewise identification, not an assertion that the physical metric is flat. Let $\mathscr D$ denote the operator in (1) with the flat frame and its connection, all terms moved to the left.

Use the Lorentz rotations and boosts and the scaling field. Write $\mathcal Z$ for their lifted derivatives on curvature components and $\mathcal Z'$ for the corresponding lifted derivatives on the equation bundle. These can be defined without choosing signs for a spinorial Lie derivative. The action of an affine homothety $F(x)=s\Lambda x$ on a covariant spinor is evaluation at $F(x)$ with each spin argument pushed forward by the spin matrix of $\Lambda$. The action on the first-order equation has in addition the factor $s$ from differentiation, acts on three unprimed and one primed indices, and uses the conjugate matrix in the primed slot. More explicitly, if the contracted divergence is $F(\bar z)=D_{q\bar z}\Psi(p,\cdot)-D_{p\bar z}\Psi(q,\cdot)$, the ordered equation components in (1) are $(F(\bar q),-F(\bar p))$. Thus in the $(\bar q,\bar p)$ ordering conjugate the primed action by $\operatorname{diag}(1,-1)$ to act on the equation rows. Thus $\mathscr D\mathcal Z=\mathcal Z'\mathscr D$ by differentiation of the exact pullback identity in constant Cartesian spin frames. In polar frames the operators are the underlying vector field $Z$ plus zero-order matrices. The latter are smooth on the rescaled annulus in local trivializations. A boost in direction $i$ has components
\[
 Z^u=-u\,\omega_i,\quad Z^v=v\,\omega_i,\quad
 Z^\theta=\frac{v+u}{v-u}\operatorname{grad}_{\mathbb S^2}\omega_i
\]
where $\omega=x/r$ is the direction. In particular
\[
 Z^u=O(u),\quad \partial_u Z^v=0,\quad
 Z\in\operatorname{span}_{C^\infty}\{\partial_v,u\partial_u,\partial_\theta\}.
\]
Conversely, rotations span angular derivatives locally. The radial combination $\sum_i\omega_i Z_i=v\partial_v-u\partial_u$ of the boosts and scaling give the other two generators. In a compact part of $t>r$ separated from the light cone these lifted fields control all derivatives at the given scale, since the boosts and scaling span the tangent space also at the centre.

In the abstract model the line $q$ for $L$ is preserved along the cone under the differential of each of the transformations. Hence an infinitesimal replacement of a $q$ argument by $p$ in the polar pullback carries an $O(u)$ coefficient, also for the conjugate indices. This proves the filtration rule for source terms: an error in either equation with $h=0$ contributes to equations with $h\ge1$ only with an $O(u)$ factor, since the three unprimed remaining entries must gain a $q$. A source in the second equation with $h=1$, having primed slot $\bar p$, contributes to the first equation of that pair or either higher pair only with an $O(u)$ factor. There is no such requirement on propagation into the $h=0$ pair. Conormal differentiation preserves these coefficient bounds. The same property holds for the action on curvature: $W_0$ contributes to any component with $h>0$ with at least one such factor.

For a word $I$ of length $j$ let $\Pi$ be the constant insertion of a scalar into the second row of pair $h=1$ in the chosen trivialization. There is a differential operator $P_I$ of order at most $j$ in $\partial_v,u\partial_u,\partial_\theta$, with smooth bounded coefficients on the fixed patch, such that
\[
 (\mathcal Z')^I\Pi N P
    =\Pi N(P_I P)+\mathcal E_I.
\]
Outside pair zero, $\mathcal E_I$ is a linear combination with bounded coefficients of conormal derivatives through order $j$ of $P$ and of $u NP$; in pair zero the bound also allows derivatives of $NP$. More precisely terms involving $NP$ or $uNP$ in this remainder have at most $j-1$ further differentiations. Indeed the scalar derivative part applied to $N P$ gives
\[
 Z N P=N\big(ZP-(\partial_u Z^u)P\big)
             -(\partial_u Z^\theta)\partial_\theta P
             +(\partial_u^2 Z^u)P.
\]
The zero-order diagonal entry of $\mathcal Z'$ is moved under $N$ by the product rule. A leakage into higher rows carries a factor $u$, and earlier leakage from pair zero can return only with such a factor. This proves the assertion by induction. Derivatives of $u$ under any $Z$ are again $O(u)$.

For the physical operator write $\mathscr D+\Delta$ in the abstract frame. Its principal difference contains only $L-\partial_v$ and $m-m_{\mathrm{flat}}$, hence only conormal derivatives with coefficients $b,a/u,E-E_{\mathrm{flat}},c/u$. For commutation of the principal difference the $j+1$-derivative terms cancel in
\[
 (\mathcal Z')^I\Delta_{\rm princ} W-\Delta_{\rm princ}\mathcal Z^I W.
\]
The remaining terms have at most $j$ conormal derivatives of $W$ and at most $j$ of these coefficients. Leakage of a singular $W_0$ term into pairs above zero always has a factor $u$: in $L W_0-m W_1$ and $N W_1-\bar m W_0$ it is confined to pair zero before the commutations, and a commuted singular entry inside $W_h$, $h>0$, carries the factor by the curvature rule. This argument would fail for an uncompensated difference in $N$, which here vanishes identically.

It follows that the high-order correction is $P_I P$ in the second slot of pair one, used with $\mathcal Z^I W$. The only differentiated product introduced into the first equation of that pair is $m(P_I P)$. No extra derivative in $\partial_v$ occurs. In particular it suffices for this step to estimate $P$ to order $j$ and its angular derivative and $uN$ derivative to that same order. These are algebraic commutation conclusions. They do not prove the required estimates on $P$ or the geometry.

