# Angular differential rotations, slope stability and mass on a characteristic cone

## SP-021. A strong optical topology without angular derivatives

**Status.** Direct characteristic-constraint calculation. It supplies past-trapped spheres and prescribed limiting Hawking mass, with no conclusion about future completeness. It uses the affine hierarchy of the bridge manuscript and its non-affine version in Cz §2. The use of separated radial profiles with equal quadratic moments is borrowed from the bridge argument.

Consider smooth vertex-cone data in affine generator coordinates $(v,x)$ with smooth vacuum vertex germ, positive area slope at infinity, and fixed round tail in some angular labels. Let $q$ be the unit round metric in those labels. Write the cut metric $\gamma=\rho^2c$ with $\det c=\det q$, and $S=\frac12c^{-1}c_v$. On the tail $c=q$, $\rho=\alpha(x)v+\beta(x)$ with $\min\alpha>0$. All initial comparisons below are made in the same affine labels, which can be pulled back to the marked vertex labels by a fixed diffeomorphism and determinant normalization. Restrict attention to finite angular comparison of values in $C^0_x$. Impose, in addition to uniform convergence of $c,S$,
\[
 \|v\Delta S\|_{L^\infty_vC^0_x}
 +\int_0^\infty\|\Delta S\|_{C^0_x}\,dv
 +\left(\int_0^\infty v\|\Delta S\|_{C^0_x}^2\,dv\right)^{1/2}
 +\sup_{v>0}\|\Delta(\rho/v)\|_{C^0_x}
 +\sup_{v>0}\|\Delta\rho_v\|_{C^0_x}\ \longrightarrow 0 . \tag{1}
\]
This includes the unweighted mixed shear topology, the log-time strong $L^2$ endpoint and uniform nondegenerate asymptotic affine slopes. The log-time angular-metric derivatives converge uniformly too. No smallness of first angular derivatives is imposed.

Choose a fixed large physical length $L$ so that all radii $\rho\ge L$ are in the free round tail. Normalize lengths by $L$ there and let $r=\rho/L$. In these coordinates the dimensionless cut metric is $g=r^2c$. The generator $l=\partial_r$ is not required to be affine. Pair its incoming normal $\bar l$ to $-2$. Let $z=-\frac12 g_{\rm spacetime}(\nabla l,\bar l)$ in the angular slots and $T=\operatorname{tr}_g N$ with $N$ the incoming second form. Write $\theta=\operatorname{tr}_g X$ for the outgoing expansion. Then $\theta=2/r$ by the determinant condition. For $\kappa$ defined by $\nabla_l l=\kappa l$ the normalized null constraints reduce to
\[
 \kappa=\tfrac r2|\widehat X|_g^2,\qquad
 (r^2z)'=r^2(-\operatorname{div}_g\widehat X+d\kappa),\qquad
 (r^2 T)'=-\kappa r^2 T+
   2(\operatorname{div}_c z+|z|_c^2-K_c).                     \tag{2}
\]
Here $K_c$ is Gauss curvature, a prime denotes $\partial_r$, and $d$ denotes angular differentiation. The first identity is Raychaudhuri with expansion $2/r$. The second and third are the torsion and traced incoming equations with non-affinity. In particular the lapse derivative term in the torsion equation is $+d\kappa$. The physical Hawking mass of a luminosity cut is
\[
 m_H=L\left(\frac r2+\frac1{16\pi}\int_{\mathbb S^2}r^2T\,d\mu_q\right).
\]
This gives the exact identity
\[
 L^{-1}m_H'=\frac1{8\pi}\int |z|_c^2\,d\mu_q
                  -\frac1{16\pi}\int\kappa\,r^2T\,d\mu_q.   \tag{3}
\]
It uses only the fixed determinant, the divergence theorem and Gauss–Bonnet. On the free round tail $(r^2 z)'=0$ and $m_H$ has a finite limit. At the starting cut $r=1$ the given data in these normalizations satisfy $z(1)=O(L^{-2})$, $T(1)=-2+O(L^{-1})$ with every fixed angular derivative, by integrating (2) on the old round tail. The constants may depend on the original cone.

We will construct profiles supported in $1<r<2$ with the following two consequences.

1. There are arbitrarily close data in (1) containing a cut of physical radius $2L$ on which **both future expansions are strictly positive**. Such a past-trapped cut can be placed at arbitrarily large $L$. Its time orientation is important.
2. For any prescribed $M>m_{\infty,\rm old}$, where $m_{\infty,\rm old}=\lim_{\rho\to\infty}m_H$ in luminosity cuts, a sequence converging as in (1) can be chosen with $m_{\infty,\rm new}=M$ exactly. This second assertion does not require a past-trapped cut at the same time. With $L$ fixed, the cost in (1) still tends to zero. The value prescribed is a limiting Hawking mass of this foliation. It is not an assertion that the ambient spacetime has a given spacelike ADM mass.

## SP-022. Exact single-pulse identity

In polar coordinates about a fixed axis take the angular metric
\[
 c=(d\vartheta)^2+\sin^2\vartheta\,(d\varphi+f_\vartheta d\vartheta)^2,\qquad
 f_\vartheta=\frac{2h\, b(r)a(\vartheta)}{\sin\vartheta}.
\]
Here $a$ is supported away from both poles and $b$ is a compact smooth radial profile. The integral $f$ is constant near each pole. Thus $c$ is the pullback of $q$ by a smooth area-preserving differential rotation and $K_c=1$ exactly. Write $e^1=d\vartheta$, $e^2=\sin\vartheta(d\varphi+f_\vartheta d\vartheta)$ for a moving orthonormal coframe of $c$. Then $(e^2)'=2s e^1$ with $s=h b'a$. The trace-free second form is
\[
 \widehat X=r^2s(e^1\otimes e^2+e^2\otimes e^1),\qquad
 \kappa=r s^2,\qquad
 \operatorname{div}_g\widehat X=(Ds)e^2,\qquad D=\partial_\vartheta+2\cot\vartheta .
\]
For the divergence use the round coordinates $(\vartheta,\varphi+f)$ at the fixed cut. The only off-diagonal component of the normalized second form is $s\sin\vartheta$, whose divergence in the azimuthal slot equals $\sin\vartheta(s_\vartheta+2\cot\vartheta\,s)$.

The new torsion produced by this pulse from zero input is $P e^1+Qe^2$. For all $r$ from the start up to the next change of axis define
\[
 H_b(r)=\int_1^r t^2 b'(t)\,dt,\qquad
 E_b(r)=\int_1^r t^3 b'(t)^2\,dt,\qquad
 J_b(r)=\int_1^r H_b(t)b'(t)\,dt .
\]
Then the exact answer to (2) is
\[
 Q=-h r^{-2}H_b Da,\qquad
 P=h^2 r^{-2}\left[(E_b+J_b)\partial_\vartheta(a^2)
                         +4J_b\cot\vartheta\,a^2\right].        \tag{4}
\]
Indeed $(r^2Q)'=-r^2Ds$, while $(r^2P)'=r^3\partial_\vartheta(s^2)-2r^2sQ$. Inserting $Q$ and $2aDa=(a^2)_\vartheta+4\cot\vartheta\,a^2$ gives (4). In these coordinates $\operatorname{div}_c z=P_\vartheta+\cot\vartheta\,P$ and $|z|_c^2=P^2+Q^2$ for the axisymmetric contribution. Preexisting torsion simply adds its old coordinate one-form divided by $r^2$ throughout, since (2) is linear with no metric-dependent coefficient multiplying $z$ except the scalar expansion. A sequence of disjoint pulses in the same axis obeys the sum of (4) provided each pulse has zero terminal $H_b$. There is no $Q$ residue to change the next $P$ under a change of moving frame.

## SP-023. Matching four quadratic radial moments

On each of finitely many disjoint subintervals of $(1,2)$ we need two disjoint smooth profiles $b_1,b_2$ with
\[
 H_i(\infty)=0,\quad E_i(\infty),\quad J_i(\infty),\quad
 C_i=\int_1^\infty (E_i+J_i)r^{-2}\,dr,\qquad
 D_i=\int_1^\infty H_i^2 r^{-4}\,dr
\]
sharing their respective values and $D_i>0$. Choose a fixed small smooth bump in logarithmic radius with $\int r b(r)\,dr=0$, using two disjoint signed pieces. This implies $H(\infty)=0$. Here the base profile may be centered at radius one and the primitives taken from zero before dilation. A dilation $b(r)\mapsto b(r/d)$ multiplies $H,E,J$ as functions of scaled radius by $d^2$. Hence the terminal $E,J$ scale by $d^2$, while $C,D$ scale by $d$. On disjoint dilates all four quantities add quadratically in the amplitudes since $H$ vanishes after every piece. Choose two triples of distinct dilation centers lying in the assigned interval, the second triple a small perturbation of the first and all centers different. The triangles of points $(d,d^2)$ have a common interior point. Use square roots of its positive barycentric weights in the corresponding triples. Take the starting bump sufficiently narrow after fixing the centers. This realizes the equal moments. $D_i>0$ holds for every nonzero pulse because $H_i'=r^2 b_i'$.

For $r$ after both profiles, the integrals of $(E_i+J_i)r^{-2}$ up to this $r$ coincide as well, by their common limit and terminal value. The same property holds for $D_i$. This is why the paired angular phases can be used at different radial times without a residual leading divergence.


## SP-024. Uniform expansion gain and realization

Choose three orthogonal axes, indexed by $j$, and in three disjoint successive radial intervals use the paired profiles of SP-023 with moments $D_j>0$. Choose a smooth cutoff $\chi(\vartheta)$ equal to one for $\pi/4\le\vartheta\le3\pi/4$ and zero near the poles. About each axis choose
\[
 a_1=\chi\cos(N\vartheta),\qquad a_2=\chi\sin(N\vartheta),
 \qquad h=A_j/N ,
\]
with fixed real $A_j$ and integer $N\to\infty$. Let $\chi_j$ denote this cutoff about the $j$th axis. Then $\sum_j\chi_j^2\ge1$ by orthogonality of the axes. All constants in the next estimates may depend on the fixed profiles, cutoffs and bounded amplitude range, not on $N,L$ for $L$ sufficiently large.

For each pair, $Q=O(1)$, $P=O(N^{-1})$, $\partial_\vartheta P=O(1)$ and $\kappa=O(N^{-2})$ throughout. The normalized metric and inverse are $O(N^{-1})$ from round in $C^0$ and bounded in $C^1$. At the end of a pair $Q=0$ and the remaining coordinate $r^2 P\,d\vartheta$ is $O(N^{-2})$ with **all fixed angular derivatives** because the equal terminal moments allow $a_1^2+a_2^2=\chi^2$ in (4). Thus at the next axis change the earlier torsion contributions are smooth and small. Initial torsion is $O(L^{-2})$ in $C^1$. All such residual one-forms cost $O(N^{-2}+L^{-2})$ in the next divergence by the $C^1$ bound on $c$ and the fact that $r$ ranges over a fixed positive interval. Cross terms in the torsion square have the same upper bound. All bounds here are for the corresponding normalized sphere norms.

Within a pair, the integral in $r$ of $P_\vartheta+\cot\vartheta P$ from zero pulse input through the end of that pair is $O(N^{-2})$. To see this, integrate the $P$ formula first and apply $\partial_\vartheta+\cot\vartheta$ afterwards. The coefficient of $\partial_\vartheta(a_i^2)$ is the common truncated $C_i$, so the high angular derivatives cancel. The $J_i$ term in $P$ also has a common integrated coefficient. Indeed $\int_1^\infty J_i r^{-2}\,dr$ has scaling $d$ and the same quadratic additivity as $C_i$, so equality was also enforced by the same barycentric choice. The truncated values agree by equality of the terminal $J_i$. Thus only fixed derivatives of $\chi$ remain. The integral of $P^2$ is $O(N^{-2})$. The $Q$ square integrates to
\[
 \frac{A_j^2 D_j}{N^2}\big[(Da_1)^2+(Da_2)^2\big]
 = A_j^2 D_j \chi_j^2+O(N^{-2})                               \tag{5}
\]
since the two $H_i$ have disjoint support and the two phases yield $(D\chi)^2+N^2\chi^2$. In particular no leading angular oscillation remains in (5).

At intermediate $r$ the right hand side of the $r^2 T$ equation other than its own coefficient is uniformly bounded by these pointwise estimates, regardless of the large derivatives of $Q$. Its divergence contains no derivative of the axisymmetric azimuthal component. Grönwall gives uniform $T=O(1)$ and the integral of $\kappa r^2T$ is $O(N^{-2})$. Integrating (2) gives the uniform final formula
\[
 4T(2)=-4+2\sum_j A_j^2 D_j \chi_j^2+O(N^{-2}+L^{-1}).          \tag{6}
\]
With $A_j^2D_j=4$, for instance, the minimum of the leading right side is four. Choose $L$ sufficiently large and then $N$ sufficiently large. The terminal $T$ is strictly positive and $\theta=1$ in normalized units. Restoring physical scaling leaves their signs unchanged. This proves the claimed strictly past-trapped sphere, conditional only on the initial optical realization described next.

Use the incoming and outgoing normalizations prescribed by the original cone up to $r=1$. For $r\ge1$ set
\[
 \frac{dv}{dr}=\frac{L}{\alpha(x)}
       \exp\left(\int_1^r\kappa(t,x)\,dt\right),\qquad
 v(1,x)=\frac{L-\beta(x)}{\alpha(x)} .
\]
Now $\partial_v$ is affine, and the induced metric of a marked affine cut is $L^2 r(v,x)^2 c(r(v,x),x)$ because changing the cut tangents by generator multiples has no effect. This gives genuine outgoing free data satisfying the affine Raychaudhuri constraint with the original vertex normalization. The underlying metric is round on collars of both join cuts and extends for all affine time with $c=q$ and positive eventual slope $\alpha\exp(-\int\kappa)$. The other null constraints determine the torsion and incoming forms in (2) by uniqueness. On compact portions the data can be realized in a future strip from the unaffected smooth vertex patch by Luk's theorem, with no uniform width as $N$ increases.

The conformal difference is $O(N^{-1})$, and its shear is $O((LN)^{-1})$ on the support, contained in a common factor annulus $c_0 L<v<C_0 L$ for positive $c_0,C_0$ independent of large $L,N$. The optical slope and $\rho/v$ differ by $O(N^{-2})$. This proves all convergences in (1), uniformly including for sequences $L\to\infty$. In a fixed angular marking, $C^1$ in $v$ of the induced metric at compact radii follows as well. With the strict area condition, the density normalization change required to return to the vertex direction metric is a fixed smooth positive factor, preserving the estimates. No asymptotic round-sector change of labels depending on $N$ is required.

## SP-025. Exact adjustment of the limiting Hawking mass

Keep $L$ fixed sufficiently far in the old round tail and vary the pulse amplitudes in a fixed bounded interval. Uniformly there,
\[
 m_{\infty,N}-m_{\infty,\rm old}
       =\frac{L}{8\pi}\sum_j A_j^2 D_j \int_{\mathbb S^2}\chi_j^2\,d\mu_q+o(1),
       \qquad N\to\infty .                                    \tag{7}
\]
Indeed subtract the old formula (3). The old torsion propagates as $z(1)/r^2$. Its square changes by $O(N^{-1})$ in the metric $c$. Its cross product with $P$ is $O(N^{-1})$. The mixed term with $Q$ is $O(N^{-1})$ after angular integration, because in the fixed round coframe $Q$ is a linear combination of $\sin N\vartheta,\cos N\vartheta$ with smooth radial-angular factors supported away from the poles, including terms suppressed by another $N^{-1}$. The difference of the moving frame from that fixed coframe is $O(N^{-1})$. Integrate by parts once in $\vartheta$ against the old smooth one-form. Contributions of earlier completed pairs to later ones are $O(N^{-2})$ on $[1,2]$. The $\kappa$ term is $O(N^{-2})$ there at fixed $L$. On the normalized tail $r\ge2$ the new residual one-form is $O(N^{-2})r^{-2}$ and its interactions have integrable $O(N^{-2})r^{-4}$ bounds. Formula (5) now gives (7). The same proof only needs the incoming normal connection of the old data to be smooth on the round tail at $r=1$.

Choose fixed positive factors $\bar A_j$ and put $A_j=a\bar A_j$. For any prescribed finite increase $\Delta M>0$, the leading expression in (7) is a positive constant times $a^2$ and crosses $\Delta M$ at a finite $a_*>0$. Continuity in the scalar amplitude follows from the finite radial ODE and the explicitly integrated round tail. The intermediate value theorem on a compact interval bracketing $a_*$ gives $a_N\to a_*$ with the exact prescribed increase. At any fixed $L$ the optical estimates of SP-024 continue to hold. This is an explicit discontinuity of the limiting Hawking mass in the strong optical topology (1) without angular derivatives.

When a fixed positive old mass is desired, one may first shrink the original data by a homothety $v\mapsto v/(1-\epsilon)$ and $\gamma(v)\mapsto (1-\epsilon)^2\gamma(v/(1-\epsilon))$. It preserves the normalized vertex tangent conventions and rescales the luminosity-cut mass by $1-\epsilon$ since all sphere lengths scale by that factor. It tends to the original data in (1) by the compact support of the shear, including at the vertex by its regularity. The above adjustment can restore precisely the lost mass with a much smaller angular pulse. This observation gives nontrivial fixed-mass perturbations. It does not place the anti-trapped sphere of (6) in that fixed-mass sequence.

**Limit of the argument.** The positive incoming expansion in (6) describes a white-hole orientation. The evolution to the future of the cone is not controlled by these estimates. In particular one cannot simply attach a Schwarzschild future along an incoming segment as independent data on the future boundary of the inner region. Large angular derivatives can be accompanied by large higher incoming curvature jets despite small (1). Further control is needed to turn this mass insertion into a future-completeness assertion.

