# UE-008. From the repaired cone through the optical compactification

**Status and scope.** Agent 1, mixed PDE and uniform existence, 27 December 2026. This is an independent derivation and adverse audit of GC-012, MS-5-slab and MS-5-end, using the files as of 02:18 UTC with a further check of the MS-4F and MS-5 updates through 02:30 UTC. I use the *larger-ball* route of UE-001–006 and the earlier hypotheses of those notes. The chosen continuation (F) of MS-4F suffices. The longer regular controlled profiles of UE-006 §1 are also covered. I find the slab estimates close. Below are the exact changes of gauge, bounds, characteristic restart and endpoint checks that justify this verdict. The off-constraint precision point in §8 was incorporated into the revised MS-5f. This implication is conditional on the earlier data construction and its uniform estimates. It does not verify those hypotheses for another reference or an arbitrary added exterior, or independently prove the general maximal-development comparison.

## 1. From the genuine geodesics to the two intersecting null data

Use the constants $k=300$, $\ell=151$, $m_{\rm tan}=106$, $V_b=3$ for the two old evolutions and the fixed margin about $V=2$. Use the natural near-Minkowski marking until after the construction. The regular vertex lies at $5/3+O(\varepsilon)$ in the past evolution's mixed time. In particular the regular geodesic calculation starts from a genuine *interior* point. At fixed $u^-$ the right side of (M2) and its tangential derivatives have errors controlled by $C\varepsilon(1+|u^-|^{-1/6})$. This is in $L^p(du^-)$ for $p<6$. The $u^-$ clock has negative derivative with respect to the marked affine time, bounded away from zero. Using the angular variation equations at fixed $u^-$ gives 92 angular derivatives, and restarting at $u^-=-.16$ in the regular region gives the $C^{88}$ family through the spatial collar. No high derivatives of a moving singular affine cut are used. The physical cut metric there costs one derivative of the family. The two angular identifications on the spatial seam are ordinary changes of coordinates in the common two-sided vacuum collar.

Choose $c_*>0$ fixed so small that $10c_*<1-c_o$, $c_*<.01$, and the regular collar covers the affine interval $[2-4c_*,2+5c_*]$. The smallness threshold is chosen **after** this choice. In unscaled units the forward optical clock on the true rays is
\[
 v^+_j(\lambda,\xi)=\lambda-1+O_{C^{86}}(\varepsilon).
\]
Put $V_0=1+c_*$, $b_0=V_0^{-1}$, $A_1=2+2c_*$, $A_2=2+3c_*$. For $A_1\le\lambda\le A_2$ replace the clock by
\[
 V_j=\lambda-1+\chi(\lambda)(v^+_j-\lambda+1)
\]
with $\chi=1$ in a neighborhood of the left endpoint and zero near the right. Extend by the true and affine expressions on the respective sides. This gives $\partial_\lambda V_j=1+O_{C^{85}}(\varepsilon)>0$. The determinant-normalized metric is the true one through $A_1$, then $q\exp(\chi\log(q^{-1}c^{\rm true}))$ with $c=q$ beyond $A_2$. This is (F) of MS-4F applied to each true regular cone, including the reference fixed before repair. Alternatively use the longer cutoff logarithm of UE-006 with its mollified profile constant on the terminal half-line. In the affine parameter solve
\[
 \phi_j''=-\tfrac12\operatorname{tr}(S_j^2)\phi_j,\qquad
 S_j=\tfrac12 c_j^{-1}\partial_\lambda c_j
\]
from the true initial values at $A_1$. Uniqueness preserves an open overlap. The lower bound on $\phi_j'$ follows from the compact-interval estimate of UE-006 and exact affine linearity thereafter. This is also the extension for which (O1) holds. In particular arbitrary exterior profiles with only angular smallness have not been substituted at this step.

In units $g^\sharp=V_0^{-2}g$ write $v=V_j/V_0$, $\lambda^\sharp=\lambda/V_0$, $x=1-v^{-1}$, $\Omega=1-x$. On $C=C_j$ the labels $\xi$ are constant on each marked generator. The physical clock nonaffinity and induced metric satisfy
\[
 \kappa_{\rm ph}=\partial_v\log(\partial_v\lambda^\sharp),\qquad
 \bar\gamma=\Omega^2(\phi_j/V_0)^2c_j.
\]
For the latter assertion a change of cut adds only multiples of the null generator to angular tangents. The affine ODE implies the $v$-Raychaudhuri equation with right side $\kappa_{\rm ph}\theta_v$. Conversely this equation forces precisely that nonaffinity since $\theta_v>0$. The initial clock speed in the actual vacuum corner therefore fixes the marked affine identification in any extension using this cut metric. Smoothness and the $C^{80},C^{78}$ small deviations required in MS-5a follow on the compact part by the inverse clock theorem, using $C^{85}$ for $c_j$, $C^{84}$ for the area and its derivative. On the tail, for one fixed $v_b$ independent of $j$,
\[
 \lambda^\sharp=v+b_0,\quad
 \bar\gamma=(A_j+\Omega(A_j b_0+B_j/V_0))^2c_{\infty,j},
 \quad \kappa_{\rm ph}=0,\quad \widehat l=0,
\]
where $\phi_j=A_j\lambda+B_j$. With (F) take $c_{\infty,j}=q$, $v_b=4$, since $\lambda=V_0v+1>A_2$ there. The coefficients are $C^{83}$ small deviations from their flat values and smooth for each repair. This formula checks the endpoint regularity of the free data directly.

## 2. Exact conversion on a two-sided strip

Fix $0<\rho<c_*/20$. On $|x|\le\rho$ we have $v^+=V_0/(1-x)>1+3c_*/4$ and $\lambda=1+V_0/(1-x)+O(\varepsilon)< A_1$. The entire old incoming segment from the genuine cone to $u^\sharp=.195$ is available, since its outer end lies in the known spatial collar and the upper ratio $.195(1-x)<1/5$. This uses the untrimmed evolution. The interval includes a neighborhood on both sides of $x=0$ of fixed width. The last truncated fraction of the old solution need never supply a Sobolev constant.

On this overlap $v=v^+/V_0$, $u^\sharp=u^+/V_0$ and
\[
 -2\nabla_{g^\sharp}v=V_0(-2\nabla_g v^+)=\partial_{u^\sharp}
       =-2\bar\nabla x,\qquad \bar g=\Omega^2g^\sharp.
\]
The last equality uses $dx=\Omega^2dv$. Let the true $C$ cut be $u^\sharp=U_j^\sharp(v,\omega^+)$ in the old shifted chart. Set
\[
 y=u^\sharp-U_j^\sharp-b_0,\qquad f=-U_j^\sharp-b_0,\qquad u=y-f=u^\sharp .
\]
In these formulas the old angular variables can also be written in terms of $(x,\xi)$. The map between $\omega^+$ and $\xi$ is the one on $C$, continued constantly along the incoming rays. Its $C^{85}$ departure from identity and that of $U_j^\sharp+b_0$ from zero are $O(\varepsilon)$. The old future front shift can depend on the filling. No convergence of that shift is required. The change of a derivative at fixed $u$ from $\partial_x$ to the old chart uses *only* $\partial_{v^+},\partial_{\omega^+}$, with bounded coefficients and derivatives. Also $u\partial_u=u^+\partial_{u^+}$. Changing the affine origin before comparison without subtracting the front would lose this identity.

Write $N,L_{\rm ph},e^{\rm ph}$ for the old front-aligned tetrad in the scaled physical metric. Its $L_{\rm ph}v=1$. The incoming-parallel unphysical frame is
\[
 N,\qquad L'=\Omega^{-2}L_{\rm ph},\qquad e_i'=\Omega^{-1}e_i^{\rm ph}.
\]
Indeed $\nabla^{g^\sharp}\log\Omega=\Omega N/2$, $L_{\rm ph}\log\Omega=-\Omega$, and the conformal correction in the $N$ derivative cancels. Let $e_i^0,L^0$ be the cut-adapted unphysical frame on $C$ extended parallel along $N$, with its screen obtained using the positive square root. Here $L^0=\partial_x$ on $C$ because it is null, tangent to its generators, has $L^0x=1$, and pairs to $-2$ with $N$. On $C$ there is a unique local screen rotation $O$ and a tilt $z$ with
\[
 O_i{}^j e'_j=e_i^0+z_iN,\qquad L'=L^0+2z_i e_i^0+|z|^2 N .
\]
For instance $z_i=(O_i{}^j e'_j)(u-U_j^\sharp)$ there, the argument written in the new labels. These functions are fixed by regular corner data and are constant under $N$. Both relations persist everywhere on the strip by parallel propagation. This is precisely the tilted frame of MS-5b since the left side is aligned on the front. The count uses one derivative of the cut and the angular map, with at least 80 orders still available. It requires no integration of high ordinary jets across the rough front. The transition of the unshifted cut frames between two angular patches is the smooth round rotation from their fixed round frames, because the square-root map is equivariant. A corresponding tensorial rotation of $z$ gives the same transition in the shifted frame.

Before the rotation $O$, with all right-hand quantities in the scaled physical frame, direct insertion into the conformal connection law gives
\[
 \begin{split}
 &n'=n,\quad h_i'=\Omega^{-1}h_i,\quad h_L'=\Omega^{-2}h_L,\quad
 l'=\Omega^{-2}(l-\Omega I),\quad l_{Li}'=\Omega^{-3}l_{Li},\\
 &T'=-n/(2\Omega),\quad s'_i=\Omega^{-2} h_i,\quad
 \mu'=\Omega^{-3}h_L,\qquad W'_h=\Omega^{-1-h} W^{\rm ph}_h .
 \end{split}                                                     \tag{I}
\]
In the Weyl formula use $d=\Omega C[g^\sharp]$ with all slots down and count the $L',e_i'$ entries. The second line that divides by $\Omega$ is used **only on this overlap**, with $\Omega$ bounded below. For example the flat $l_{\rm ph}=I/(v-u)$ gives $l'=uI/(1-u\Omega)$. The screen rotations acquire the ordinary derivative of $O$ along $L',e'_i$, which differentiates only its $(x,\xi)$ variables. The angular change leaves $a/u,c_i/u$ regular, since $L'u=\Omega^{-2}L_{\rm ph}u$ and $e'_iu=\Omega^{-1}e_i^{\rm ph}u$. The coefficient of $\partial_\xi$ in $L'$ includes the smooth derivative of the angular map with respect to $x$. Thus all startup conormal estimates through order 30 and the extra angular estimates follow from the old bounds. For $W_0$ one uses the mixed radial $L^2$ estimate at $x=0$ with weight $|u|^{2/3}$, not the borderline pointwise estimate. The old 300-order bounds suffice in the original chart also in the short collar from $s=-c_o$ to $C$ by UE-006 §3. The 240-order reserve pertains to those original labels. Only the stated lower orders are needed in the new coordinates. In the ordinary collar $y\le-b_0+.25-.06x$ the upper end stays separated from zero by more than $.60$ on this strip, so the available orders there follow by the ordinary coordinate chain rule.


## 3. Regular equations, corner hierarchy and ordinary collar

With $R_{abcd}=\bar g(e_a,R(e_c,e_d)e_b)$ the physical vacuum equation in this optical gauge reads $\bar\nabla^2\Omega=-\Omega S$. Here $\bar\nabla\Omega=N/2$, and the null differentiated norm gives $S_{aN}=0$. Commuting derivatives on $N_c$ gives
\[
 -N_aS_{bc}+N_bS_{ac}-2\Omega(\nabla_a S_{bc}-\nabla_b S_{ac})
       =-\bar R_{Ncab}.
\]
The first two terms cancel the corresponding Schouten terms. This proves the Cotton sign in GC-012. The contracted Bianchi identity gives $\nabla^a d_{abcd}=0$. In particular
\[
 NS_{bc}=\tfrac12 d_{NcNb}+2\Omega S_b{}^j S_{jc},\qquad
 (n_{ij},h_i,h_L)=(-2\Omega T_{ij},\Omega s_i,\Omega\mu).
\]
The screen-frame Ricci identities give
\[
 Nl_{ij}=2T_{ij}+\Omega d_{jLNi}-n_{ik}l_{kj},
 \qquad Nl_{Li}=2s_i+\Omega d_{iLNL}+2h_k l_{ki}.
\]
For example $(\bar g\owedge S)_{jLNi}=2T_{ij}$. The trace-free symmetric projection of $d_{jLNi}$ is zero by the spinor decomposition. The angular Cotton equation follows using $(\nabla_i S)_{jk}=\mathcal D_i T_{jk}-n_{ij}s_k/2-n_{ik}s_j/2$. The analogous commutator on $L$ gives (5) of GC-012. In computing that equation the $L$ coefficient of $[e_i,e_j]$ is zero by symmetry of $n$, and the $N$ coefficient differentiates a parallel frame.

On an adapted outgoing sheet $l_{Li}=0$, $l=l^\top$, $\kappa=-\Omega\mu$. The connection law at the generator gives $\kappa=\Omega^{-2}\kappa_{\rm ph}$. Cotton with directions $L,i$ and last index $L$ or $j$ gives
\[
 \begin{split}
 \mathcal D_L s_i&=e_i\mu-2l_{ij}s_j+\tfrac12 d_{NLLi},\\
 \mathcal D_L T_{ij}
    &=\mathcal D_i s_j-h_j s_i-l_{ik}T_{kj}+\Omega T_{ij}\mu
                                      +\tfrac12d_{NjLi}.
 \end{split}
\]
For the first formula the potential terms $h_i\mu+\kappa s_i$ cancel. For the second, $(\nabla_LS)_{ij}=\mathcal D_LT_{ij}+h_i s_j+h_j s_i$ and $(\nabla_iS)_{Lj}=\mathcal D_i s_j+h_i s_j-l_{ik}T_{kj}+\Omega T_{ij}\mu$. The optical equation is $\mathcal D_L l=-\Omega\mu l-l^2-\Omega d_{\cdot L\cdot L}-\mu I$. Put $\theta=\operatorname{tr}l$, $A=2+\Omega\theta$. Then
\[
 L\theta=-A\mu-\theta^2/2-|\widehat l|^2,\quad
 (\Omega\mu+\theta)A+LA=A\theta/2-\Omega|\widehat l|^2.
\]
Using $\mathcal D_L d\theta=dL\theta-l\,d\theta$ cancels $d\mu$ in $J=d\theta+A s$ and gives exactly (6) of GC-012.

On $C$ use these equations in the cut frame. The prescribed metric controls $l$, its angular connection and $P_{Lij}$ by $[L,e_i]=(P_{Lij}-l_{ij})e_j$. The optical equation and clock determine $W_4,\mu$ through order 78 using division only on the part with $\Omega\ge1/v_b$. Both vanish identically on the terminal part. For $h=3,2,1,0$ use the first spin rows in that order. Row three has no $B_m W_5$, and the $C_L$ coefficient vanishes. The coefficient $B_L$ is $-\Omega(s_1+i s_2)$, and $A_m$ uses the screen rotation and $s$. Thus the equation closes linearly with the $s$ equation. Next row two and the $T$ equation are linear in $W_2,T$ with the preceding fields known. Rows one and zero are successive linear equations. At each step only an already determined field is differentiated in angle. The last common reserve is $78-4=74$ in $(x,\xi)$.

For mixed jets take $N=\partial_y$ and $m=E\partial_\xi+cN$. At $C$, $c=0$, $L=\partial_x$. At normal level $j$ the frame, connection and Schouten jets follow from the $(j-1)$st derivatives of their transport equations. The $(j-1)$st derivatives of the $NW_{h+1}$ equations use only lower jets with at most one additional angular derivative. In $N^j(LW_0-mW_1)$ the possible $Na\,N^jW_0$ is linear, and $mN^jW_1$ is known at a further angular cost of one. The unknown $\partial_xN^jW_0$ is determined by this linear evolution from the old corner. The bound $74-2j\ge30-j$ for $0\le j\le30$ supplies all mixed jets needed in the collar. At each higher finite order there are finite bounds for each fixed repair.

Here and in the ordinary continuation below one may use the following version of (S3). Let the upper graph be $y=D(x,\xi)-b_0$ with $D$ bounded above and below by positive constants. For the collar it is independent of angle. For the unshifted final domain it depends on angle. Put $r=y+b_0$, and $F$ equal to the frame coefficients, connection and Schouten. The system $NF=\mathcal Q(F,d,\Omega)$ is algebraic on the right with smooth fixed chart coefficients. For ordinary derivative order $j$ let $W^{[j]}, F^{[j]}$ be arrays of all partial derivatives through $j$, using model differences in the small collar. Gronwall on each fixed $(x,\xi)$ applied after multiplication by $e^{-Mr/2}$ gives
\[
 \int_{\mathbb S^2}\sup_{0\le r\le D(x,\xi)}
      e^{-Mr}|F^{[j]}(x,r,\xi)|^2\,d\xi
 \le C\left(\|F^{[j]}(x,0)\|_{L^2_\xi}^2+
            \int_{r\le D(x,\xi)}e^{-Mr}|W^{[j]}|^2\,dr\,d\xi
            +e_j(x)\right).                                     \tag{C}
\]
In the collar $e_j=0$ after including all lower differences. In the individual high-order application it suffices to take $e_j$ bounded by a repair-dependent constant for the undifferentiated backgrounds. At most one high jet occurs in each product, with the rest bounded. The $-M/2$ term is favorable and $C$ is independent of $M\ge1$. In particular (C) on a nonconstant graph never differentiates a characteristic function of a partial spherical section. It follows from the scalar Gronwall inequality and Cauchy–Schwarz on a uniformly bounded ray length.

Use all four ordinary pair currents with weight $\exp[-M(x+r)]$ in the collar. At $j=30$ a principal commutator has at most 31 derivatives in total and neither factor above 30. All but one factor have at most 15 derivatives, covered by the order-16 bootstrap. Differentiating the weight gives $-cM$ times the weighted full curvature density since $dx+dy$ is temporal. Formula (C) allows the commutator estimates with the same exponential and constant independent of $M$. Choose $M$ large, then use the $O(\varepsilon^2)$ initial fluxes and discard the nonnegative upper and final fluxes. The spacetime $H^{30}$ norms of all differences are $O_M(\varepsilon)$. Four-dimensional Sobolev gives the stated $C^{26}$ smallness. Its constant is uniform for $X\downarrow0$ because the old overlap is included and the collar heights are uniformly positive and affine. The estimates on the negative part of this fixed extension are the old regular bounds.


## 4. Conormal current and fluxes

The shifted region is $-b_0+.10\le u\le U=.19-.04x$, with $0\le x\le X\le1$. The lower boundary lies strictly inside the ordinary collar. The upper differential $du-U' dx$ has inverse norm $U'-a+|c|^2<0$. The frame is smooth for each existing portion. For the uniform estimate write $w=|u|$, $D=(\partial_x,uN,\partial_\xi)$, $k_s=24$, $\ell_s=13$, $B=\varepsilon^{3/4}$. Use the norms of MS-5b. Low derivatives through 15 of an $M_{24}$ quantity have pointwise bounds by two angular and one $x$ derivative at fixed $u$. The interval of integration can always include $[-\rho,0]$ since $U$ decreases. All weights below are applied outside the derivatives.

For $Q=T(m,m)$ and $C_{\bar m}=l(\bar m,\bar m)/2$ the direct computation gives
\[
 \begin{split}
 NQ&=W_0+2\Omega\operatorname{tr}T\,Q,\\
 NC_{\bar m}&=T(\bar m,\bar m)-\tfrac12(nl)(\bar m,\bar m),\\
 -C_{\bar m}W_0&=N\mathcal P+(NC_{\bar m})Q+
                  2\Omega C_{\bar m}\operatorname{tr}T\,Q,\qquad
 \mathcal P=-C_{\bar m}Q .
 \end{split}                                                     \tag{P}
\]
Here $(T^2)(m,m)=\operatorname{tr}T\,Q$ and $d_{NmNm}=2W_0$. The potentially singular factor always comes from the trace-free part of $T$ or $n$. Its $M_{24}$ weight is $w^{1/6}$. The correction obeys
\[
 M_{24}(w^{1/6}\mathcal P)+
 S_{24}(w^{-1/4}\mathcal P,\partial_\xi\mathcal P,uN\mathcal P)
      \le C B^2 .
\]
For the extra angular derivative, use $\partial_\xi\widehat l$ in $M_{24}$ against $Q$, or $\partial_\xi T$ in $S_{24}$ against $\widehat l$. If the extra derivative lands on a low factor, use the lower pointwise bounds. In $uN\mathcal P$ the only curvature term is $u C_{\bar m}W_0$. When $C_{\bar m}$ carries a high derivative use its $L^2_xL^\infty_u L^2_\xi$ norm against $w^{2/3} W_0$ in $L^\infty_x L^2_u L^\infty_\xi$. When curvature is high use $|u|\le w^{2/3}$. These two placements also cover a high coefficient of $m=E\partial_\xi+(c/u)uN$ acting on the correction. The worst squared weight exponents in the remaining terms are $4/6$ and $2/6+1/2$, both below one.

Take the spin rows of MS-2a for $d$. Replace the second entry of pair one by $W_2-\mathcal P$ *before* commuting, leaving all other pairs unchanged. The first row now has the additional $m\mathcal P$ and the second row the last two terms of (P). In particular, for $Z=uN$ one has $NZ^j=(Z+1)^jN$. Substitution of the corrected second equation into this identity leaves no $N\mathcal P$ and no derivative exceeding order $j$ in the commutator, since $(Z+1)^j-Z^j$ has degree $j-1$. There is no $L\mathcal P$ in the principal part. Angular and $x$ derivatives commute with $N$.

For the linear model the only row using $W_0$ is pair zero, since $C_L=C_{\bar m}=0$ in the model. The commutator of $D^I$ with the model coefficients leaves order at most $|I|$ on curvature. Thus all linear errors are bounded by a fixed constant times the norm with density
\[
 \mathcal B=\sum_{|I|\le24}
       \left(w^{4/3}|D^IW_0|^2+|D^IW_1|^2+
                w^{-1/2}\sum_{h=2}^4|D^IW_h|^2\right)
\]
in the row $L^2$ bounds with weight $w^{2/3}$ on pair zero. This holds with the same scalar weight on both norms. For the nonlinear commutators at most 25 derivatives are distributed, each factor has at most 24, and the lower count is at most 12. The $W_0$ placement uses its mixed bound as above or its weighted high norm. The only $W_0$ in a higher pair after (P) is $C_LW_0$, where $C_L$ gains $w^{3/4}$ and $3/4>2/3$. In the other spin products a singular coefficient occurs on $W_{h+2}$ in the first rows or $W_{h+1}$ in the second. In higher pairs that index is at least two. Low singular coefficients cost $w^{-1/6}$ against a high entry controlled with $w^{-1/4}$. High singular coefficients against low curvature cost at most $w^{-2/6}$ in $L^2_u$. Pair zero has its positive weight. The nonlinear error thus costs $C B^2$ in the stated residual norms.

For a commuted pair $(Y,Z)$ use $|Y|^2L+|Z|^2N-2\Re(\bar Y Z m)$, a future null vector or zero. Use row weights $w^{4/3},1,1,1$ and multiply by $H_M=\exp[-M(x+2\operatorname{sgn}(u)\sqrt w)]$. Differentiating the exponential gives $-M H_M$ times the contraction with $dx+w^{-1/2}du$. In the model that contraction equals
\[
 \sum_h k_h(|Y_h|^2+w^{-1/2}|Z_h|^2)
\]
for each word, with $k_h$ the respective row weights. In the uncorrected variables it dominates $\mathcal B$. The corrected entry costs $O_M(B^3)$ after integration by (P). The frame errors containing $a,c$ are bounded using $|a|+|c|\le C B w$ and the same density. In $N(w^{4/3})$ one only pays $C w^{1/3}|D^IW_1|^2$. In $m,L$ the derivatives of $w^{4/3}$ have the extra factor $O(Bw)$. Divergences of $L,m$ have bounded perturbations by the connection formulas. The divergence of $N$ uses only $\operatorname{tr}n$ and even the weaker $CBw^{-1/6}$ deviation estimate would cost at most $CB\,\mathcal B$ on the respective second entries. Transition and partition terms cost at most $C H_M\mathcal B$ plus integrated $C_M B^3$. Consequently a fixed large $M$, chosen before the smallness threshold, absorbs all bounded linear terms with constants independent of $X$ and of the filling. Smoothness at every fixed repair permits integration on both halves with cancellation of traces at zero, since the scalar weights are continuous there and have locally integrable derivatives.

The $dx$ flux sees only the first entries. The outgoing front flux on the negative half sees $W_2-\mathcal P,W_3,W_4$ for the three upper rows because $a=c=0$ there. Discard the corrected entry, keeping both higher unmodified traces. The lower artificial cut has absolute flux $O_M(\varepsilon^2+B^4)$. Indeed its shifted derivatives of curvature through 24 use at most 24 derivatives of the translation and tilt, against the ordinary $C^{26}$ collar bounds. The correction uses one further derivative of the tilt from $l$, within the $H^{25}$ bootstrap. The initial flux uses (I) and the old mixed estimate. These bounds prove (S7) with right side $C_M(\varepsilon^2+B^3)$, including the $W_3,W_4$ traces at the front. The expression is $O_M(\varepsilon^2)$ since $B^3=\varepsilon^{9/4}$.


## 5. Geometric recovery without a derivative loss

Compare the actual fields to the compactified Minkowski tetrad translated by the *same* $f$ and rotated by the *same* $z$. In particular $R=1-(u+f)\Omega$, $R_*=1-u\Omega$,
\[
 T^0=I/(2R),\quad s^0=z/R,\quad \mu^0=2|z|^2/R,\quad
 c_i^0=z_i-R^{-1}\mathring e_i f,\quad
 a^0=|z|^2-\partial_x f-2z_iR^{-1}\mathring e_i f .
\]
This follows directly by evaluating $S$ on the rotated frame, then evaluating $du$ on that frame. The derivative of $z$ in a differentiated screen vector multiplies $N$ and disappears from its screen rotation. At the fixed negative lower cut the differences of these variables, $E,b$ and screen rotations are $O(\varepsilon)$ through 24 in the mixed norms by the ordinary collar estimate, including terms with one derivative of $f$ multiplying a small collar error. No such estimate on $l$ at this stage is necessary.

The following order of recovery avoids a circular use of top derivatives. All $M,S,H$ orders below are 24 unless indicated.

1. Tracing the $NT$ equation and subtracting the tilted model gives $N\Delta\operatorname{tr}T=(2\Omega/R)\Delta\operatorname{tr}T+2\Omega|\Delta T|^2$. Differentiate also in one extra angular direction. In the collar the initial trace uses one extra derivative of $f$ but no derivative of $z$ because $S_{aN}=0$ makes $T$ tilt-invariant. Products of one $S$ extra derivative with a low singular factor are bounded in $L^2_xL^1_uL^2_\xi$ by Cauchy–Schwarz and $2/6<1$. When the extra derivative is low its weighted supremum follows from the lower $M$ bounds. A differentiated coefficient of $R^{-1}$ contributes a high derivative of $f$ only with a small deviation factor. Gronwall improves both trace norms in $M$. Next $N\Delta s$ has an index-one curvature source and $\Delta T$ multiplied by $s^0$ or a small coefficient. The $\Delta c$ equation uses $Nc_i=-h_i-n_{ij}c_j$ with $c^0=O(B)$ in $M$. Thus both improve to $O(\varepsilon)$.
2. Subtract the exact model angular Cotton equation from the actual one. In its contraction the vertical trace part uses the previous trace ODE and $\Delta c$. On $\widehat T$ the term is $(c/u)uN\widehat T$ and is $O(B^2)$ by (S1) and the two placements for $uW_0$ in §4. The angular frame error on the tilted model trace carries a derivative of $f$ with a small coefficient. The $T s$ terms use the improved $\Delta s$, with $s^0$ small. Angular principal errors multiplying $\widehat T$ cost $O(B^2)$ by the extra derivative bootstrap. Hence $S(\operatorname{div}_q\widehat T)=O(\varepsilon)$ after removal of the bounded radial round factor. The round identity $2\|\operatorname{div}_q V\|_2^2=\|\nabla_q V\|_2^2+2\|V\|_2^2$ for symmetric trace-free tensors, commuted with rotations, gives $S(\widehat T,\partial_\xi\widehat T)=O(\varepsilon)$. By (S1) also $S(w^{2/3}N\Delta T)=O(\varepsilon)$. Average a starting value in $.08<u<.12$ or $-.4<u<-.3$ on the respective side. The primitive costs $Cw^{-1/6}$ by Cauchy–Schwarz on that side. This improves $M(w^{1/6}\Delta T)$ without integrating $W_0$ across zero.
3. The $N$ equations now improve $\Delta\mu,\Delta E,\Delta b,\Delta a$ and the screen rotations in $M$. Their linear inputs are the known differences of $s,T$, curvature of indices one and two, and bounded model coefficients. For instance $Na=-h_L-n_{Li}c_i$ and $NP_{Xij}=\Omega d_{jiNX}-n_{Xk}P_{e_kij}$. The terms with $n$ are radially integrable. All other deviation products are $O(B^2)$ as in step 1. Since $\mu^0$ is quadratic, $\mu=O_M(\varepsilon)$ here, where this notation refers to the mixed norm. Evaluating at $a=c=0$ gives (S9) from the two tilted formulas above. It gives $f$ through order 24 and $z$ through order 23 at $O(\varepsilon)$ using the initial cut and the fixed $x$ length.
4. At the front the model $l$ vanishes, and the optical equation together with the $J$ identity of §3 has linear sources $\mu,W_4,W_3$ controlled by the preceding step and (S7). The derivative of $|\widehat l|^2$ costs $O(B^2)$ by the extra angular bootstrap for $\widehat l$. Commute round angular derivatives through 24, use spherical integration by parts for $b\partial_\xi$, and bound the commutator by $C\|b\|_{H^{24}_\xi}$ times the angular energy. This coefficient is integrable in $x$ at cost $O(B)$. Gronwall and induction on the number of $\partial_x$ derivatives using the equations give $H^{24}$ bounds $O(\varepsilon)$ for both $l,J$ on the front. Next integrate $Nl$ from the front subtracting $uI/R_*$. The tilted $T^0$ can be replaced by $I/(2R_*)$ at cost $O(\varepsilon)$ by step 3. All sources are known in the radial $L^1$ norm or linear in the difference with bounded model coefficients. This improves $M(l-uI/R_*)$. For $l_{Li}$ the $W_3$ primitive gains $w^{3/4}$ by Cauchy–Schwarz with the $w^{-1/4}$ norm, also after conormal differentiation by the formula $u\int_0^1 F(tu)\,dt$. The $s,h$ terms can still cost $B$ here at the highest order.
5. Extend the $Nl$ difference estimate from the artificial lower cut through the ordinary collar to $C$. A derivative on its variable endpoint uses the $Nl$ equation and lower tangential derivatives of $l$, never a 25th derivative of $z$. The source curvature and $T$ there are algebraic transformations of regular fields, evaluated using $f$ through order 24. At $C$ differentiate $L=L^0+2z_j e_j^0+|z|^2N$ in the direction $e_i^0$ in place of $e_i$, allowed by $\nabla_N L=0$. The linear derivative term paired with $e_j$ is $2(1+b_0\Omega)^{-1}\nabla_i^q z_j$. Terms involving a linear $z$ with the old normal rotation vanish in the model. Perturbations of the angular coefficient of $\nabla z$ cost at most $C\varepsilon B$ with the $H^{25}$ bootstrap on $z$. This proves (S10) with $H^{24}$ remainder $O(\varepsilon+B^2)$. The model $uI/R_*$ at this cut differs from $-b_0 I/(1+b_0\Omega)$ by $O(\varepsilon)$ in $H^{24}$ using step 3. Thus all angular-containing derivatives of $z$ through order 24 improve, and $\partial_x^{24}z$ improves by (S9) using $\partial_x f$. Hence $H^{24}(z)$, then $H^{25}(f)$, improve. So do $M(s,h)$ without the model tilts and the weighted $l_{Li}$ estimate of step 4. At the cut the same (S10) supplies the angular-containing derivatives of $z$ through 25. For the missing pure derivative use $l_{Li}$ with the differentiating vector changed by a multiple of $N$ to $\partial_x+2z_i e_i^0$ tangent to $C$. Its term with a derivative of $z$ is $2(\partial_x+2z_i e_i^0)z_j$. This bounds $\partial_x^{25}z$. Finally average the $Na,Nc$ equations over radial fractions from zero to estimate $a/u,c/u$. In $n c$ the bootstrap $c=u(c/u)$ provides the factor to offset the singular $n$.
6. At the front $J-A s$ gives $d\theta$. The symmetric $l$ there satisfies (5) of GC-012 with source $\Omega d_{kLij}+\delta_{ki}s_j-\delta_{kj}s_i$, bounded in $H^{24}$ by (S7) and step 5. Round inversion gives the extra angular derivative on $\widehat l$. Away from the front the equation for $N\widehat l$ has linear angular principal sources after differentiation
\[
       (2/R_*)\partial_\xi\widehat T+
                 (\Omega/R_*)\partial_\xi\widehat l .
\]
The isotropic and skew pieces of the differentiated $l$ drop out of the linear symmetric trace-free projection. The first source uses precisely the $S$ angular derivative from step 2, and the nonlinear terms use the same radial product estimates as in step 1. This improves $M(\partial_\xi\widehat l)$. Contract (5) on the first and third slots. Writing $l=\widehat l+\theta I/2+\vartheta J_q/2$ with the round skew matrix $J_q$, the remaining derivatives are a gradient and a rotated gradient, orthogonal on each complete round sphere. The vertical terms use $c_iNl$, the known curvature and connection bounds. Perturbations of the principal angular coefficients cost $O(B^2)$ by the extra derivative bootstrap. The round orthogonality after rotation commutations now improves $S(\partial_\xi l)$.


## 6. Uniform regular band and individual ordinary jets

The $dx$ flux of (S7) and two angular derivatives give the lower mixed $W_0$ norm. Dyadic Sobolev in $u$ with one $uN$ derivative gives $|D^jW_0|\le C\varepsilon w^{-7/6}$ through $j=14$. For $W_1$ use angular Cotton, which recovers both real components from $d_{Nkij}$. The vertical term $c_iNT$ then costs $C B\varepsilon w^{-1/6}$. Lower derivatives of the other terms are bounded by $C\varepsilon w^{-1/6}$ after model subtraction, through 14 by the available reserve. Integrate $N(W_2-\mathcal P)$ from the lower regular cut. Through 13 the $W_1$ terms and the last two terms of (P) cost at worst $C\varepsilon(1+w^{-1/3})$, and the terms in $W_2$ itself are integrable using the $dx$ flux and angular Sobolev. For $NW_3,NW_4$ use the same flux on derivatives of $W_1,W_2,W_3$. For $W_4$ itself use the bulk with one $x$ derivative and two angular derivatives and the fixed earlier overlap to bound the radial $L^2$ uniformly in $x,\xi$. The singular coefficients against these radial $L^2$ bounds cost only $w^{-1/6}\in L^2_u$. Commuting $uN$ uses the identity in §4. This proves the claimed lower norms, including bounded $W_2-\mathcal P,W_3,W_4$ through 13. On $.04\le u\le .13$ the conormal frame differentiations are equivalent to ordinary ones. Inverting the frame matrix algebraically therefore gives the required uniform $C^{12}$ control of $\bar g$ and $C^{10}$ control of $d$ including their regular endpoint limits. The lower curvature bound on the unscaled regular inner ball used below follows from the old cap jets. All the uniform estimates improve $B$ strictly for the chosen threshold.

For a fixed filling assume a last $X\le1$. Here only finiteness independent of the truncation at $X'<X$ is required. Along the first Bianchi row the coefficient on $W_0$ is bounded in low conormal norms. Its other terms through order 12 have worst power $w^{-1/3}$ from $B_mW_2$ using $W_2=(W_2-\mathcal P)+\mathcal P$. Commuting gives a bounded linear system in these $W_0$ jets since $a/u$ is bounded. Along $L$ one has $L\log w=a/u$, so a sufficiently small band stays within a fixed larger band back to $x=0$. Gronwall and the individual initial values yield
\[
 |D^{\le12}W_0|\le C_{\rm fill}w^{-1/3}.
\]
Integrate (S1) to get $T$ unweighted through 12. Then $NW_1$ is integrable through 11. The correction $\mathcal P$ now has no singular power at those orders. Reapply $LW_0$ to get the unweighted bound through 10. These arguments are uniform as $u\to0$ from both sides and apply at zero by smoothness on earlier slices.

The normal induction has the following explicit reserve. If $N^{j-1}$ is bounded through $r=10-2(j-1)$ additional conormal derivatives, the algebraic $N$ transports give $N^j F$ through $r$, the second rows give $N^j W_{h+1}$ through $r-1$, and the commuted $LW_0$ equation gives $N^j W_0$ through $r-2$. In the second rows the possible $\bar mN^{j-1}W_h$ requires only one conormal derivative by the $c/u$ bound. In the first row the term $j(Na)N^j W_0$ is bounded times the sought unknown. All other commutator terms are known or have lower normal order. The term $mN^jW_1$ takes exactly the second conormal order. This proves all ordinary derivatives through four by $j=4$. Passing to the unshifted $C$ frame through these low orders is harmless, using at most five derivatives of the shift and tilt.

At higher orders use the uncorrected ordinary currents on the **whole** unshifted domain ending at $D=b_0+U+f$ in (C). This bypasses any dependence on uncontrolled higher derivatives of the front. At order $j\ge5$ lower factors have at most $\lfloor(j+1)/2\rfloor$ derivatives. This is at most four for $j\le8$, and at most $j-4$ for $j\ge9$. For the latter use the previous spacetime $H^{j-1}$ estimate with three successive first-order Sobolev embeddings in dimension four, $W^{1,2}\to L^4$, $W^{1,4}\to L^8$, $W^{1,8}\to L^\infty$. Each has a uniform domain constant by the Lipschitz map $(x,r,\xi)\mapsto (x,r/D(x,\xi),\xi)$ and the old overlap. Apply each first-order estimate to the ordinary scalar jets already differentiated in the original coordinates. This takes no high derivative of the graph. The exponential estimate of §3 with (C), the finite fluxes on $x=0,C$ and the spacelike upper graph now gives the next $H^j$ estimate. Induction gives every finite order for this filling. No division by $1-X'$ occurs.

It follows that all unshifted frame, metric and $d$ jets have continuous one-sided limits up to $X$. At the rim use that $U+f$ is strictly decreasing with Lipschitz slopes, so paths to the last slice stay on the given side, and nearby points can be compared by paths of length comparable to their coordinate distance. The front lies in the interior of each incoming face. Its null geodesics in the $x$ parameter have bounded speeds, and the integral of the Lipschitz norm of their angular velocity is small. The angular flow and inverse are thus nonsingular. The ordinary geodesic variation equations with the now bounded smooth unshifted metric bound all higher derivatives of the flow. Inverting on its cuts yields the smooth front graph and then the tilt by tangency. These facts give actual limits of all jets as $X'\uparrow X$.

## 7. Characteristic restart and exact matching

If $X<1$ the physical metric and conformal fields have smooth limits with $\Omega>0$. Write $v_X=(1-X)^{-1}$, $D(\xi)=b_0+U(X)+f(X,\xi)$. For application of Luk, arXiv:1107.0898, Definition 2 and Theorem 2 with the families exchanged, use the common-end affine coordinates on the two input sheets
\[
 s=\frac{y+b_0}{D(\xi)}\quad\text{on }x=X,\qquad
 r=\frac{D(\xi)}{\partial_v\lambda^\sharp(v_X,\xi)}
             \big(\lambda^\sharp-\lambda^\sharp(v_X,\xi)\big)
                         \quad\text{on }C .
\]
At their corner $\partial_s=DN$, $\partial_r=D^{-1}\partial_v$ with physical pairing $-2$. The angular torsion expressed as $-g^\sharp(\nabla_{e_i}N,\partial_v)/2$ gains $e_i\log D$ under this boost. Use the actual corner values throughout. The affine first variational and trace constraints on each face hold by the intrinsic cut-metric formulas and Raychaudhuri. Smoothness, positive angular determinant and all finite input norms on the closed incoming face and a short outgoing face follow from §6 and the hierarchy in §3. These facts are sufficient for the smooth two-strip theorem. No uniform physical width as $X\uparrow1$ is needed.

Restore $v|_C$ by taking the null normals to its given cuts, normalized by $g^\sharp(N,\partial_v)=-2$, then affinely parametrizing from $y=-b_0$ and holding $\xi$ fixed. Along those rays $N$ is orthogonal to the angular Jacobi fields and has constant pairing $-2$ with the variation in $v$. Both identities follow by differentiating along $N$ using $[N,\partial_\xi]=[N,\partial_v]=0$ and $g^\sharp(N,N)=0$. Consequently $N=-2\nabla_{g^\sharp}v$ in the resulting chart, and the nonzero transverse pairing prevents a loss of rank at $x=X$. The angular Jacobi matrix is positive definite there in the sense of its cut Gram matrix. The entire face is embedded in the canonical strip. Local inversion on its compact closure gives a uniform smaller chart there. For injectivity, any pair of coincident points with $x$ widths tending to zero has a limiting pair on the common face. The limits coincide by its embedding, contradicting local inversion. The canonical outgoing parameter $r$ increases with the new $x$ at the common face by transversality and its orientation at the corner. Only the future side of that face is needed.

For the upper rim one can briefly extend the smooth coefficients for the geodesic coordinate ODE, then check coverage by the last outgoing null graph. In shifted coordinates an outgoing graph $u=F(x,\xi)$ satisfies
\[
 F_x=a-b\partial_\xi F-|c-E\partial_\xi F|^2.
\]
At the rim $F=U(X)$ is constant, so the initial slope gap from the desired $U$ is $a-|c|^2+.04> .02$ for small input. In the $y$ chart both slopes acquire the same $f_x$. Thus the continuation of the desired graph lies strictly on the supplied side of the canonical upper null boundary. The lower boundary is exactly $C$. This justifies taking a compact shorter strip in the recovered coordinates without using any metric extension off the physical domain for the solution.

For smooth gluing, on $x=X$ in the unshifted frame the cut metric determines the incoming shape by half its $y$ derivative. The parallel angular frame follows by $NE_i=-n_{ij}E_j$ from the same cut orientation. Thus $T=-n/(2\Omega)$ and $W_0$ are known by $NT$. The first second-row equation and the transports for $s,c,P_{e_i jk}$ are a joint ODE in $y$ with $W_0$ and its angular and $N$ derivatives known. Next solve for $W_2,l_{ij}$ by the following second row and $Nl$. Then determine $\mu,P_{Lij},a,b$ by their $N$ equations, and $W_3,W_4$ by the last second rows and $l_{Li}$ by its transport. In the second rows the derivative of the preceding entry uses just $E,c$ and its already known angular and $N$ derivatives. Corner values coincide from the hierarchy on $C$. This proves equality on the whole common face. Induct in $\partial_x^j$. The first rows at order $j-1$ give the new derivatives of $W_0,\ldots,W_3$ since $Lx=1$. The $N$ transports of geometry never use $W_4$, so they give linear ODEs for the new geometry derivatives. The last second row gives the new $\partial_x^jW_4$ with its tangential value on $C$. This proves equality of all jets, including mixed derivatives. The joined metric is a smooth vacuum metric, and the strict bootstrap margins persist for a shorter interval. This excludes every $X<1$.

At $X=1$ only the individual limits of §6 are used. They supply smooth one-sided compactification, with nondegenerate frame and metric, through the full regular band and on the portion between the marked cone and the future cut. There is no invocation of a physical characteristic theorem at infinity.


## 8. Cauchy ball and conformal wave endpoint

The inner part $t=1.1$ ends at $v=1,u=.1$ in scaled units. Its regular cap has mixed time $5(1.1)/6<1$ and the annular part has $u\ge.1$. The old Jacobi arguments through order 13 use only regular curvature derivatives with the 151-order reserve and give the stated $C^{12}$ metric closeness. On the outside the function $A$ of MS-5e agrees with $1.1-v$ near zero, has $A'\le-.02$, and satisfies
\[
 .1-.02-\int_0^{.02}(1-s)^{-2}\,ds>.059,\qquad .059<A\le.1 .
\]
The cut lies in the regular band with a fixed margin. Its exterior induced model metric $-4A' dx^2+(1-A\Omega)^2q$ is positive uniformly. The same $u$ on the common open strip and the small angular identification of §2 justify the smooth joining of the ball. With $T,\rho,\Theta_0$ as in MS-5e the factor $\Theta_0/\Omega=2/\sqrt{(1+4u^2)(4+\Omega^2)}$ is strictly positive and smooth there. The coordinate transformation is smooth in Cartesian polar form at the central point, and $\rho$ strictly increases to the edge. In particular the graph $T=H(\rho)$ is smooth, uniformly spacelike and can be extended with fixed margin. The rescaled all-down Weyl field is $d_*=(\Theta_0/\Omega)d$ on the outside. No radial differentiation of a quotient with a vanishing denominator is necessary.

The scalar-curvature equation for $\psi$ has the stated sign from $R[\psi^2G_*]=\psi^{-3}(-6\Box_{G_*}\psi+\psi R[G_*])$. The scalar and wave-map gauges with the prescribed data require at most ten map jets for the order-six Cauchy data with one transverse derivative of $P$, since $6+1+2+1=10$. The same count is sufficient for $d$ using the already smooth $d_*$. Their normal jets are found recursively by solving for the second time derivative. Thus $C^{12},C^{10}$ on the metric and rescaled curvature suffice.

I checked the reduction against T.-T. Paetz, arXiv:1306.6204, §3.1, specifically the formulas for the reduced covector and tensor wave operator before (3.11). For each lower slot $\lambda$ the exact added term is
\[
 2P_\lambda{}^\sigma+\delta_\lambda{}^\sigma-
      \mathrm{Ric}_\lambda{}^\sigma+\widehat\nabla_\lambda H^\sigma .
\]
Indeed expanding $R^{(H)}$ and the antisymmetric correction in that definition adds exactly $\widehat\nabla_\lambda H^\sigma$ to the negative actual Ricci term. At the schematic slot $\mathrm{Ric}_\lambda{}^\sigma-\partial_\lambda(G^{ab}\Gamma^\sigma_{ab})$ this leaves
\[
 2P_\lambda{}^\sigma+\delta_\lambda{}^\sigma-
      \partial_\lambda(G^{ab}\widehat\Gamma^\sigma_{ab})
             +\widehat\Gamma^\sigma_{\lambda\rho}H^\rho .
\]
The last term is lower order and vanishes on genuine solutions in the gauge. It matters for the exact tensorial operator on the extended unconstrained data. The updated MS-5f includes it. The reduced system is diagonal quasilinear wave type with smooth first-order sources on the nondegenerate cylinder. For $H^6\times H^5$ the fifth spatial commutations distribute at most seven derivatives with no individual order above six, since a derivative hits the principal coefficient in every commutator. After elimination of second time derivatives the lower factors are controlled by $H^2$ spatial Sobolev. The energy of the difference obeys $E'\le CE$ in a fixed small ball about the smooth background. The cylinder time needed for the outside of the initial ball to influence a full future slice is bounded before smallness using a uniform positive speed of timelike spatial travel on the compact sphere. This gives the required finite interval of smooth reduced existence.

For a point of $\mathcal D=\{\tau>0\}\setminus J^+(E_{\rm out})$, a small widening by $-\lambda\,d\tau^2$ leaves its entire compact past based inside $\mathring K$. This follows by compactness of uniformly Lipschitz causal curves and closedness of the limiting cones. A first invalid time for the conformal identities on this widened past cannot have $\Theta=0$. At a zero the identity $|d\Theta|_G^2=2\Theta s$ supplies a null direction annihilated by $d\Theta$, including the case $d\Theta=0$. Along the corresponding past null geodesic, strictly contained in the widened past at earlier times, $\Theta''=-P(\dot\gamma,\dot\gamma)\Theta$ with zero final values. This contradicts earlier positivity. At a positive top the local physical Cauchy solution, scalar-curvature solution and wave map agree with the existing germs on a slightly lower base. To justify using a base patch of diameter tending to zero, solve the reduced local problems first on a fixed chart spanning the top, where positivity and the smooth extended data give a common local existence time. Restrict to the domains from the valid part of the base using intermediate velocity ellipsoids strictly between the two metric cones. The short-time gauge map is identity to first order on the base, so two nested intermediate ellipsoids allow this domain comparison in both coordinates. The compact top and strict inequalities give local validity past the supposed first invalid time. This use of physical uniqueness does not require a uniform physical existence time at $\Theta=0$.

At a future boundary point of $\mathcal D$ the curve from $E_{\rm out}$ is a null geodesic by timelike push-up. The initial variation of the squared interval is $-2G(Y,V)$, so it starts on $\partial K$ in the inward normal direction, with initial tangent parallel to $\nabla_G\Theta$. Those signs also follow from the optical formula $\bar\nabla\Omega=N/2$ at the joining cut's edge. Equation (E1) extends to that generator by limits from $\mathcal D$ and again yields $\Theta=0$ along it. These arguments do not require smoothness of the entire future boundary.

## 9. Time endpoints and scope of completeness

On the retained compact old region the piecewise regular times in UE-003 and UE-005 bound causal speeds and exhaust the possible exits. The join $v=1$ is optical, so a causal curve can cross it only in the indicated direction. A null geodesic remaining there follows $N$ to the ball at $u=.1$. The outside has temporal function $u+1+x$ up to its compactified closure since the inverse norm is $-1-a+|c|^2<-1/2$ for small input, and the collar covers the lower end. A future curve cannot exit through a regular marked point from strictly inside by the inequality $d\sigma/dt_*\ge-C\sigma$ for a nonnegative defining function and the local velocity ellipsoids. The vertex has its ordinary regular cone neighborhood. A past-inextendible curve above the ball reaches its open portion by compactness of the past inside $\mathcal D$ down to $\mathring K$. Below it, $x$ cannot increase to the past in the exterior, and the fixed compactified metric and compact inner regions give all remaining endpoints on the marked cone.

For a future unphysical null affine parameter $s$, a bounded increasing temporal parameter $t_*$ gives
\[
 \frac{d}{dt_*}\log\frac{dt_*}{ds}
   =\nabla^2t_*\left(\frac{d\gamma}{dt_*},\frac{d\gamma}{dt_*}\right).
\]
In a compact regular piece the normalized speeds are bounded. The right side is bounded for each repair. This gives a limiting point and positive finite speed at the last time. Regular points allow continuation. At an endpoint on $x=1$ below the ball, including its omitted edge, or at the future boundary of $\mathcal D$ above the ball, the respective conformal factor is positive and at most $C(b-s)$ before the limiting parameter $b$. The physical affine integral of its inverse square diverges. This proves future null completeness for arbitrary interior initial null vectors on the joined manifold. The marked inward normals enter the manifold transversely, hence have infinite affine length from every positive cut in the marking. The argument proves the stronger interior assertion needed for the four-segment argument of MS-5h. That argument uses an extension with bounded Christoffels in a chart and the given past and collar conditions. Its limiting displacement $sBz+o(s)$ is uniform from the geodesic acceleration bound and the smooth-image dependence. Brouwer's fixed point theorem applies to the closed parameter ball as written. The universal embedding and existence of a common Cauchy surface in the regular class remain the distinct MG input.

**Conclusion.** With the specified larger old range, fixed collar and clock, and the earlier uniform bounds, I did not find a residual loss of regularity, weight or boundary coverage in this implication. The raywise estimate (C), the explicit two clocks and slope gap of §7, and the exact tensorial lower-order term of §8 are useful details to keep. The uniform bounds near the Cauchy ball and finite individual bounds on the full slab play different roles. Only the former enter the smallness threshold for the conformal evolution.

