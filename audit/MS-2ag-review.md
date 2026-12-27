# Independent mixed-PDE audit of MS-2a through MS-2g

**Scope and status.** This checks the local files copied to this directory at approximately 01:20 UTC on 27 December 2026. The calculations concern smooth a priori bounds, on the specified complete spherical annuli, with an already constructed optical front. They do not prove the hypotheses on original RSR data, construction of the optical slab, control of the central timelike cap, convergence to the punctured development, or a global end. I found one row-sign convention to specify in the lifted equation action, and several boundary or regularity points to make explicit. Conditional on the stated smooth-slab hypotheses, I do not see a fatal loss in MS-2a–g. I give separate finite-scale regularity estimates below to close a possible continuation issue at the front.

## A. Spin convention and the pair correction

With $g=-2\epsilon\bar\epsilon$, $N=p\bar p$, $L=q\bar q$, $m=p\bar q$, the polarized entries are $g(m,\bar m)=2$, $g(N,L)=-2$. For real $X$,
\[
 \nabla_X N=2\Re A_X\,N+B_X\bar m+\bar B_Xm,\qquad
 \nabla_X L=-2\Re A_X\,L+C_Xm+\bar C_X\bar m .
\]
The formulas for complex directions are obtained by complex-linear extension, so the conjugate of a coefficient evaluated at $\bar m$ is used for the conjugate coefficient in direction $m$. In particular $B_m=n(m,m)/2$ and $B_{\bar m}=\operatorname{tr}n/2$, using symmetry of $n$. The Riemann sign in the notes gives $R_{mNmN}=2W_0$, $R_{\bar m L N\bar m}=0$. Since $N$ is parallel and the screen frame is parallel along it,
\[
 N B_m=-W_0-(\operatorname{tr}n)B_m,\qquad
 N C_{\bar m}=-\tfrac12(n l)(\bar m,\bar m).
\]
The scalar sign in (2) is therefore correct. The term $-C_{\bar m}W_0$ is exactly $NP-(NC_{\bar m})B_m+(\operatorname{tr}n)P$. The correction in the first row is $+mP$ and in the second removes $NP$. No $LP$ enters. The different uses of the second curvature component in pair one and pair two are legitimate because the displayed current is a sum of the respective pair currents.

**Sign clarification to MS-2c.** Put $F_{A'BCD}=\epsilon^{EF}\nabla_{EA'}\Psi_{FBCD}$, $\epsilon(p,q)=1$, $\epsilon^{pq}=-1$. With the three unprimed slots fixed, the ordered pair of equation residuals in (1) is
\[
     \big(F(\bar q),-F(\bar p)\big).
\]
In fact $F(\bar q)$ begins with $LW_h-mW_{h+1}$, and $F(\bar p)$ with $\bar m W_h-NW_{h+1}$. Thus the lifted action on these two entries uses the ordinary primed pullback in the ordered $(\bar q,\bar p)$ frame **conjugated by** $\operatorname{diag}(1,-1)$, or equivalently the frame $(\bar q,-\bar p)$. This should be stated when claiming the exact intertwining relation. A literal use of the unsigned primed matrix in the two residual slots gives incorrect off-diagonal signs. The correction changes none of the vanishing orders, filtration estimates, or derivative counts.

## B. Current and commutator checks

For $-2Q(\cdot,T,T,K)$ the contractions with $N,L,m$ are respectively $-2\sum k_h|W_h|^2$, $-2\sum k_h|W_{h+1}|^2$, $-2\sum k_h W_h\bar W_{h+1}$. The ordered coefficients of the product $(1+x)^2(u^2+v^2x)$ are exactly those in (4). The norm of each $J_h$ is the sum of $-4|W_h W_{h+1}|^2$ from the null directions and $4|W_h W_{h+1}|^2$ from the angular directions, so the future causal assertion holds. In flat space the angular spin terms disappear at a round normal frame. For pair zero the $LW_0$ coefficient of $W_0$ is $-1/r$, the $NW_1$ coefficient of $W_1$ is $4/r$. Together with $\operatorname{div} L=2/r$, $\operatorname{div} N=-2/r$, the result is $\operatorname{div}J_0=6|W_1|^2/r$.

Take the normalized current in MS-2d. The $D=\mu v^2w^{4/3}\chi(w)$ variation satisfies $L D=(2/3)D/v$ away from the cutoff derivative. At $1/16\le w\le1/8$ that derivative costs $C\mu v$, absorbed by the $u^2/v$ term at small fixed $\mu$. The terms $N D$ and $6D/r$ are bounded by $C\mu v$ there and down to zero. The $H$ derivative along $N$ is $-\lambda w^{-1/2}/(2v)$ and along the flat $L$ is $\lambda s\,w^{-1/2}/(2v)$. These give the claimed signs and the $w^{-1/2}$ damping on entries of index at least two. The formula (5) with $t$ need not be used at an outer face close to $t=0$. The direct $v^{-1}$ computation applies there, including $u/v$ near $-1$. In a physical frame,
\[
 \operatorname{div}N=\operatorname{tr} n,\qquad
 \operatorname{div}L=\operatorname{tr}l+\kappa,\qquad
 \operatorname{div}e_i=\sum_j P_{e_jij}-h_i .
\]
Only the first contains the singular incoming shape. Its $h=0$ second component has the harmless factor $w^{2p-d}$, and all other second components have the stronger multiplier damping. The angular multiplier derivative has an extra $c=O(Bu)$, and the $L$ derivative has an $a=O(Bu)$ error. Thus the displayed estimates are stable under the bootstrap assumptions.

For the commutators, a boost has $Z^u=-u\omega_i$, $Z^v=v\omega_i$, $Z^\theta=(v+u)(v-u)^{-1}\operatorname{grad}\omega_i$. The line of $L$ is preserved on the model cone, so under a pullback $q$ has a $p$ coefficient vanishing there. A loss of one outgoing spin argument costs $u$, and prior factors of $u$ remain because $Zu=O(u)$. A second-row pair-one source leaking to the first row has the same factor from its primed slot, with the sign clarification in A. The scalar identity
\[
 ZNP=N(ZP-(\partial_u Z^u)P)
            -(\partial_u Z^\theta)\partial_\theta P+
                           (\partial_u^2 Z^u)P
\]
uses $\partial_u Z^v=0$. Repeated differentiation gives the diagonal $N(P_I P)$ plus the lower-order leakage claimed. The product derivative introduced in the first row has only $m(P_I P)$, with $m=E\partial_\theta+(c/u)uN$. The principal perturbations themselves are conormal and the top-order derivatives on $W$ cancel exactly in the commutator. This would not be true of a general difference in $N$.

The margin in the weights is genuine:
\[
 p=2/3,\quad d=p-1/2=1/6,\quad b_*=1/2,\qquad
 2d+b_*=5/6<1,\quad 4d=2/3<1,\quad
 (1+b_*)/2=3/4>p.
\]
A high derivative of a coefficient times a low derivative of $W_0$ uses $L^2_v L^\infty_u L^2_\theta$ for the first and $L^\infty_vL^2_u L^\infty_\theta$ for the second, after the weight. Low singular incoming coefficients multiplying higher curvature in pairs above zero see index at least two or the $u$ filtration factor. A product containing two singular incoming coefficients and a regular coefficient costs $w^{-2d}$ with a positive square-integrability margin. The $C_L W_0$ term has weight $w^{3/4}$. These checks include the replacement by the different pair representatives in the lower-order flat terms.

For the global current choose the initial physical dyads by the positive-definite square root identification of the initial angular metric with the round one, and the same patched oriented frame labels. Parallel transport along $N$ and the null rotations in (G7) then keep the physical and model rotation transitions identical. If corrected representatives are selected locally, patch them after summing the uncorrected spinorial currents. Derivatives of angular partitions in the divergence hit only the correction discrepancy, not a leading curvature square. This is the geometric condition behind the patch argument in MS-2d.

## C. Geometric recovery checks

The gradient identity gives $n_{Li}=-2h_i$ with the sign in (G1). Along $N$, $[N,X]=-h_X N-n_{Xi}e_i$, and every tetrad field is parallel along $N$. Consequently
\[
 N\Gamma_{XYZ}=R_{ZY N X}-n_{Xi}\Gamma_{e_iYZ},
 \qquad N X^\mu=-h_X\delta^\mu_u-n_{Xi}e_i^\mu,
\]
including the moving-frame coefficient variation. In particular $Nh_L=-R_{L N N L}/2+2|h|^2$. The symmetric trace-free part in the $Nl$ equation annihilates the curvature contribution even when the transported screen is nonintegrable. In the Codazzi commutator $[e_i,e_j]$ has zero $L$ coefficient by symmetry of $n$. Its $N$ component is allowed and annihilates the parallel differentiated field. The sign $\varsigma=1$ for $n$, $-1$ for $l$ is correct.

On $u=0$, $[L,e_i]=P_{Lij}e_j-l_{ij}e_j$ since the $L$ contributions cancel and $l_{Li}=0$. Direct differentiation of $h_i=-g(\nabla_{e_i}N,L)/2$ gives
\[
 \mathcal D_L h_i=-e_i\kappa-2l_{ij}h_j-\tfrac12R_{L N L i}.
\]
Writing $H=d\theta+\theta h$, the $\theta\,d\kappa$ in $dL\theta$ cancels the opposite term from $\theta\mathcal D_Lh$. The remaining trace coefficient in the $h$ terms is
$\theta^2 h/2-\theta l h=-\theta\widehat l h$. This reproduces (G6), in particular its $-3H/v$ background.

For the tilted comparison with $R=v-u-f$, $e_i=e_i^0+z_i N$, $L=L^0+2z_i e_i^0+|z|^2N$, one has $\nabla_{e_i^0}N=-e_i^0/R$ in the original flat frame. Thus the coefficients along $N$ of $\nabla_{e_i}N$ and $\nabla_LN$ are $z_i/R$ and $2|z|^2/R$. The coordinate correction $\partial_v|_y=\partial_v|_u-f_v\partial_u$ gives the sign $a^0=|z|^2-f_v-2z_iR^{-1}\mathring e_i f$. Derivatives of $z_i$ in $\nabla_X e_i$ pair to zero with a screen vector. In $l_{ij}$ they do survive, with the factor $2(2v)^{-1}$ in (G12) on the initial cut. In $l_{Li}$ the direction tangent to the initial cut differs from $L$ by a multiple of $N$, which annihilates $L$ under covariant differentiation. The coefficient of $\partial_v z_i$ in this derivative is exactly two, since a derivative of $|z|^2 N$ pairs to zero with $e_i$. The angular transport term is $2 b^A\partial_A z_i$. This supplies the genuinely distinct pure-$v$ derivative at order $k+1$.

The following points matter in using these identities.

1. **Outer collar.** Choose the fixed-ratio outer cut $u=-c_o v$, with $c_o<1$ close enough to one that its entire interval to $y=-v$ lies in the known smooth collar. Use the bootstrap bound on $f/v$ to ensure this. The physical initial cut $u=-v-f$ need not be a fixed-ratio sphere. Transport equations and the known collar must be used to reach it. In an $H^k$ trace at that variable endpoint, chain-rule terms involving $\partial_u$ use (G2). In the equations for $l,l_L$ the needed endpoint jets involve strictly lower derivatives of $l,l_L$, curvature jets from the smooth collar and derivatives through $k$ of $f,z$. This is why (G12) need not assume the sought $O(e)$ bound on the top derivatives of $z$.
2. **Trace equation.** The exact trace subtraction is $N(\operatorname{tr}n)_\Delta=2R^{-1}(\operatorname{tr}n)_\Delta-|n_\Delta|^2$. At one extra angular derivative, the worst product is a factor in $S_k$ times a low $w^{-d}$ factor. This belongs to $L^2_vL^1_uL^2_\theta$, enough for the primitive. Using an unweighted $L^2_u$ estimate for the same product without further input would be unjustified. On the initial collar $n$ is independent of the null rotation as a screen matrix, and its additional angular differentiation at fixed $u$ uses at most the assumed $k+1$ derivatives of $f$.
3. **Codazzi.** At the first use, the trace and $h_i,c_i$ differences have been controlled before the shear inversion. On $\operatorname{tr}n^0$, the frame error in the angular operator is multiplied by an angular derivative of $f$, already $O(B)$. The $c_iN\widehat n$ term is legal because $c_i/u$ is controlled and $uW_0$ has the required $L^2$ bound. Connection and frame errors acting on $\widehat n$ multiply a second small factor. Thus (G10) with the round operator follows; the kernel on trace-free symmetric tensors is trivial. The resulting $S_k$ bound gives a starting point on each side of $u=0$ for the weighted half-interval primitive. Integrating the absolute value of $W_0$ across zero from (7) alone would be false.
4. **Tilt recovery.** The first term in (G11) directly gives the increment of $f$ in $H^k_\omega$ bounded by $CRe$ on a shell of radius $R$. The geometric sum is $O(Re)$, with no logarithmic factor. After this first step $z$ is controlled through $k-1$. In (G12) the round connection term multiplying $z$ is linear and nonzero. First use the estimate only through $k-1$, obtaining order $k$ with one angular derivative. Equation (G11) with the bound on $\partial_v f$ supplies the missing pure $v$ derivative at order $k$. Return to (G12) at order $k$, then use $l_{Li}$ for the last pure derivative. Reversing this order would lose a derivative.
5. **Extra derivative of $l$.** On the front the gradient is $d\theta=H-\theta h$. For the angular estimate of $\widehat l$ use (G4) on the front. Off the front, contracting (G4) yields the sum of a gradient and a rotated gradient on the round reference space, which are orthogonal even for nonzero sphere means. The error between the angular operators costs a low frame error times the bootstrap extra angular derivative. In $N\widehat l=-\mathrm{tf}\,\mathrm{sym}(n l)$ the linearized expression is $(\widehat l-\widehat n)/(v-u)$. Thus the extra derivative in the trace or twist appears only with a second small factor and only inside an ordinary $u$ integral. This gives the additional $M_k$ bound without requiring an extra derivative of $W_2$.
6. **Low curvature estimates.** The most expensive dyadic embedding for $W_0$ through $l+1$ uses $l+1+1+1+2=l+5\le k$ derivatives. The $w|W_0|$ bound costs $w^{-(p-1/2)}=w^{-d}$. This suffices in (G4) for $W_1$. The equations for $W_2-P,W_3,W_4$ use the given $S_k$ estimates at low order plus one $v$ and two angular embeddings and one conormal derivative. They do not require an uncorrected trace of $W_2$ on the front. The restriction of the lifted derivatives to $u=0$ controls the top traces of $W_3,W_4$ by triangularity. To use this as a flux, integrate the shell inequality on the **negative-$u$ side** ending at $u=0$. On that boundary $du$ has the favorable sign and the angular correction in pair one need not be subtracted.

**Qualification on shell truncations.** The Sobolev inequalities at a fixed ratio have constants independent of the final upper $v$ endpoint only if a preceding overlapping interval of fixed rescaled length is available, or if one uses the independent initial collar bound on the very first short shell. The estimates in MS-2g are full-sphere statements. A truncation deleting part of every sphere cannot be combined with the round Codazzi inversion without an additional extension argument. The shell current itself is more local than this geometry recovery.
## D. Finite-scale continuity and regularity through the front

**Additional a priori lemma.** Work on smooth approximations with a fixed $v_{\rm in}>0$ and a finite upper $V>v_{\rm in}$. Suppose the estimates (7)–(9) and the geometric recovery bounds are uniform on the already constructed annuli $v_{\rm in}\le v<V$. Assume complete spherical sections across a fixed neighborhood $|u/v|<s_0$ of the front, with $0<s_0<1/3$, and a smooth initial segment with finite ordinary derivative bounds near $v_{\rm in}$. The following constants may depend on $v_{\rm in},V$ and the initial higher derivatives. They are **not** estimates uniform as the filling radius tends to zero. On a smaller neighborhood of the front, ordinary curvature and metric derivatives are bounded up to the endpoint $V$ to finite high order. This addresses a local continuation issue. It does not provide a solution outside the annular region.

### D1. Removing the singular weights at low order

It is enough to work in fixed physical units, since only finitely many shells are being considered. Write $D$ for the conormal derivatives and $l=\lfloor k/2\rfloor+1$. The first row of pair zero is
\[
 L W_0=m W_1+(4 A_L-C_m)W_0+
               (4 B_L-2 A_m)W_1-3 B_m W_2 .                    \tag{D1}
\]
There is no singular incoming coefficient on $W_0$. On commuting through $l-1$ derivatives, $[D^I,L]$ is a combination of conormal derivatives of order at most $|I|$ with bounded coefficients. This follows from $L=\partial_v+b^A\partial_A+(a/u)u\partial_u$ and (9). Similarly $m W_1$ costs one further conormal derivative and $c/u$ remains bounded. The inhomogeneity in the $W_0$ system is therefore bounded by $C w^{-2d}$, including $B_m W_2$, and its linear homogeneous coefficients are bounded. In this paragraph $w=|u|/v$.

Along $L$ characteristics, $L\log w=a/u-1/v$, bounded in physical units on the finite range. The small bootstrap in each annulus gives $|a/u|\le C B/v$ and hence $Lw<0$ off the front. Backward characteristics either reach the initial smooth face or a side $w=s_1$ for any fixed smaller band. On that side the conormal estimates and local Sobolev give bounded data. Gronwall in the finite $v$ interval shows
\[
 \sup_{|I|\le l-1}\|w^{2d}D^I W_0\|_\infty\le C_{\rm fin}.
\]
The argument is first made for $u\ne0$. In the estimates that follow, unweighted bounds extend to $u=0$ by smoothness of each approximation. The constants are chosen independently of an upper truncation $V'<V$.

Now the equation for $Nn$ has right side bounded by $C_{\rm fin}w^{-2d}$ through $l-1$ conormal derivatives, using (9) on both incoming coefficients in $n^2$. Since $2d=1/3<1$, **at this stage** integration across zero is allowed. The commutator $[N,u\partial_u]=N$ is handled by induction in the number of these derivatives, or by writing $N(u\partial_u)^j=(u\partial_u+1)^j N$. Thus $n$ is bounded without a singular weight through $l-1$. Use (G4) with $n$ and $e_i=E_i^A\partial_A+(c_i/u)uN$ to bound $W_1$ without the weight through $l-2$. This uses the fact that $R_{kN12}$ gives both real parts of the complex $W_1$. Also $W_2-P$ is bounded at these orders by the integral argument of MS-2g, and $P$ is now bounded because $B_m$ is. The same argument there bounds $W_3,W_4$. Returning to (D1) through $l-3$ derivatives gives the unweighted bound
\[
 \max_{h,\,|I|\le l-3}\|D^I W_h\|_\infty+
   \max_{|I|\le l-3}\big(\|D^I\Gamma_{\rm real}\|_\infty+
                                \|D^I X^\mu\|_\infty\big)\le C_{\rm fin},
                                                                    \tag{D2}
\]
where $\Gamma_{\rm real}$ denotes all the actual connection coefficients of (G1) and $X$ ranges over the tetrad. The regular coefficient ratios in (9) are available at the same orders. Supremum norms near a side can always be taken on a slightly larger fixed band separated from its edges.

Ordinary transverse jets can already be recovered at low order. For $K=l-3$, induction gives bounded $D^I N^j W_h$ for $|I|+2j\le K$. Given order $j-1$, first use $N W_{h+1}=\bar m W_h-T_{\bar m,h}$ and (G2) to bound the $j$th derivatives of entries $1,\ldots,4$ through conormal order $K-2j+1$, and those of the actual connection and frame at least to that order. The commutators $[N,m]$ and $[N,L]$ have only $N,e_i$ derivatives with coefficients of (G1), so $[N^{j-1},m]$ uses at most $j-1$ ordinary transverse derivatives. Next commute $N^j$ into (D1). The source $m N^j W_1$ now has conormal order $K-2j$ available. The highest new $N^j W_0$ in $[N^j,L]W_0$ is linear and has bounded coefficient, and every other term is already known. Repeating the characteristic estimate bounds it. No unestimated ordinary derivative of $a/u,c/u$ is needed because the $N$ commutators have been taken before writing $L,m$ in conormal coordinates. At $k=12$ this gives full ordinary curvature derivatives through order two.

### D2. Ordinary high-order spacelike estimates on the finite range

There is a way to recover considerably more regularity than the two-derivative count of D1. In a narrow annulus about the front use $t=u+v$ and $T_0=N+L$. The gradient satisfies
\[
 g^{-1}(dt,dt)=-(1+a)+\sum_i c_i^2,
\]
so these slices are uniformly spacelike by (9). The frame and inverse frame are uniformly controlled and the slice geometry is uniformly equivalent in $C^0$ to the product radial and angular charts in this fixed finite range. All connection coefficients, in particular $\nabla T_0$, are bounded by (D2).

Choose $0<\delta$ small with $2\delta<s_0$. On the two side bands $\delta\le |u|/v\le2\delta$, the conormal derivatives span ordinary ones with bounded coefficients. The estimates (7), (9) give $L^2$ bounds for $\nabla^j R$ through $j=k$ on those bands. Indeed a covariant jet is a sum of derivatives of curvature through $j$ with frame and connection coefficients differentiated through $j-1$, and all low factors are bounded by the available embeddings. By coarea choose fixed ratios $s_- \in[-2\delta,-\delta]$, $s_+\in[\delta,2\delta]$ with finite total $L^2$ traces of all these jets on those two sides. The selection can be made on the full open range $v<V$ by the monotone bound on its integrals. Only absolute bounds for the flux on those sides are used.

For each $j\le k$ use the Bel–Robinson current of $\nabla^j\Psi$ with the three remaining slots contracted against $T_0$ and the auxiliary covariant derivative indices paired by the positive metric $g+T_0^\flat\otimes T_0^\flat/2$ or its inverse. This is the same spinorial construction as (4), applied to each ordered jet in a positive orthonormal auxiliary frame. Its future flux controls the squared full jet on a $t$ slice, is nonnegative on the outgoing boundary $v=V'$ because $\nabla v=-N/2$ is past directed, and has divergence bounded in absolute value by
\[
 C|\nabla T_0||\nabla^jR|^2+
       C_j|\nabla^jR|\sum_{i+h=j-1}|\nabla^i R|\,|\nabla^h R|,      \tag{D3}
\]
with the sum empty at $j=0$. Indeed the auxiliary pairing derivative and contractions with $T_0$ cost $\nabla T_0$. The contracted divergence on a jet commutes past $j$ covariant derivatives with the curvature commutator; the undifferentiated divergence vanishes by vacuum Bianchi. The commutators are precisely of the indicated quadratic orders. The other spinorial factor is the conjugate one. This formulation does not differentiate a chosen angular frame to high order.

Integrate (D3) between two spacelike slices with $v\le V'<V$ and $s_-\le u/v\le s_+$. To keep the slice Sobolev constants uniform, take a fixed starting $t_0$ with $v_{\rm in}(1+s_+)<t_0<(1+s_-)V$ in the already smooth region, and $V'$ sufficiently close to $V$. The case of a short final range can equivalently be handled by restricting the argument to a smaller $\delta$ and to a regularly covered earlier compact interval. On the slices with $t_0\le t\le(1+\delta/2)V'$, the radial interval is
\[
 \left[t/(1+s_+),\ \min\{V',t/(1+s_-)\}\right],
\]
with length bounded below by a positive constant independent of $V'$ near $V$. It includes every point of the smaller band $|u/v|\le\delta/2$ near the upper endpoint. Thus all scalar slice Sobolev inequalities needed here use fixed constants. No trace outside the spacetime is invoked.

Let $X_j(t)$ be the sum of $L^2$ norms of $\nabla^iR$ for $0\le i\le j$ on this slice portion. From the scalar Sobolev embeddings $H^1\hookrightarrow L^6$ and $W^{1,6}\hookrightarrow L^\infty$ and the pointwise Kato inequality
\[
 |d_\Sigma |Q||\le C(|\nabla Q|+|\nabla T_0|\,|Q|),
\]
one obtains $\|\nabla^iR\|_\infty\le C X_{i+2}$. The norms of jets here use the positive auxiliary pairing. The inequality follows by differentiating that pairing and by Cauchy–Schwarz in the auxiliary metric. The embeddings require only the scalar coordinate inequalities on the fixed charts with the $C^0$ comparisons. They do not require high derivatives of the metric.

The $j=0$ energy bound follows by Gronwall, using the fixed side integrals and the smooth initial $t_0$ portion. For $j=1,2$ bound the lower undifferentiated curvature factor in (D3) by (D2). At $j\ge3$, the lower of the two indices in the quadratic term satisfies $i\le\lfloor(j-1)/2\rfloor$, so $i+2\le j$. Its $L^\infty$ norm is bounded by $C X_j$, while the other $L^2$ factor is bounded by $X_{j-1}$ from the preceding energy. Thus the source is bounded by $C(1+X_{j-1})X_j^2$ after integration over a slice. The flux of order $j$ gives $X_j^2$ after summing lower energies, so induction and Gronwall give $\sup_t X_k(t)\le C_{\rm fin}$ independent of $V'$ near $V$. In particular $\nabla^iR$ is bounded pointwise through $i=k-2$ in the smaller band, with the original ordinary bounds away from it.

To convert these estimates into the transported coordinates, start on a fixed side in the ordinary region and integrate (G2) at fixed $v$. On that side the conormal estimates and the ordinary four-dimensional Sobolev embedding give bounded coordinate derivatives of the frame and connection through $k-3$, since $k-(k-3)=3>4/2$. At order $i$, coordinate derivatives of curvature components are determined by the covariant jets through $i$ and coordinate derivatives of the frame and connection through $i-1$. Ordinary derivatives of (G2) therefore form a linear system at top order with bounded coefficients and bounded lower-order source. Gronwall gives bounded ordinary frame and connection derivatives through $k-3$, and the metric follows by the algebraic tetrad formula. This use of (G2) may start from any regular fixed ratio strictly within the smaller band and separated from zero, where the off-front estimates apply. One obtains finite one-sided ordinary limits through $k-4$ at the upper endpoint.

**What this adds.** If a smooth annular bootstrap remains valid at a fixed nonzero inner scale, an uncontrolled ordinary transverse derivative at the front cannot by itself preclude high finite regularity up to the terminal incoming sheet. The argument is local to the annulus. A Cauchy or characteristic continuation around the entire sheet still needs compatible continuation at the lateral sides and at the centre. In particular a timelike interface at positive $u/v$ is not a free incoming null datum.

## E. Remaining proof obligations for the proposed multiscale application

* The front $u=0$ must be the actual null hypersurface through the smooth centre in each approximate development. Alignment of the parallel screen and regularity of its transported labels are hypotheses in the displayed calculations. The bootstrap can use them while smooth, but a global chart with no prior caustic has to be produced by continuation.
* On the inside $u/v>0$ a fixed-ratio radial boundary is timelike in the flat model. Its flux is not sign-definite. Summing the normalized estimates over scales requires a matching central current or an independent control of that lateral flux. In D2 the use of a finite unweighted lateral flux is a consequence of a priori annular bounds, not a proof of those bounds.
* Uniform control of $W_0$ as $v_{\rm in}\to0$ has not been proved by D1. For example an unweighted initial curvature of a regularization may grow with the inverse filling length. The useful uniform statement remains the conormal weighted one. Unweighted persistence on each fixed development is compatible with convergence only in a weaker topology.
* The spacelike puncture repair needs the precise annular radial regularity of the original RSR exterior in a compatible identification. Nothing in the spinor current alone supplies those initial bounds. The large-time or complete-end theorem needs a separate argument and cannot follow solely from a bounded number of finite-scale ordinary derivatives.

