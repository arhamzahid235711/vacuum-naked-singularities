# Nondegenerate expansion, angular oscillations and a Schwarzschild end

These are independent results about a proposed variant of the outgoing characteristic construction. All null frames use $\langle L,\underline L\rangle=-2$. The affine normalization matters. A width is measured by affine length along the paired incoming normals, with the initial outgoing generator fixed. We use $R=2M$ for the Schwarzschild radius. In GF-061 onward the variable $r$ is an affine parameter on the perturbed outgoing cone. It is areal radius only in the model used for comparison.

* GF-060 rules out the short incoming strip argument for a nondegenerately expanding end attached at the past horizon or at an advanced-time cut near the photon sphere. This is an exact obstruction, including angular deflections and boosts fixed by the outgoing normalization.
* GF-061–063 construct explicit smooth vacuum outgoing data with vanishing perturbation in the strong radial shear norm, nondegenerate expansion and a prescribed positive limiting Schwarzschild mass through the **first incoming second fundamental form** at a large round cut. The approximation of that form is uniform. Its interior oscillation is large.
* GF-064 gives a second obstruction for this family in the displayed affine foliation. The incoming null congruence from some intermediate cuts cannot have radius-size smooth width.

None of these results asserts a spacetime extension through the required interior, a new proof of complete null infinity, or impossibility of such a proof by other methods. Priority is unverified.

## GF-060. Cost of access to the horizon at positive asymptotic slope

**Assumptions.** Let $v$ denote an affinely normalized generator parameter from a regular vertex. Write $\gamma(v,x)=\phi(v,x)^2c(v,x)$ in fixed vertex labels, $\det c=\det q_0$ for the unit round vertex metric, $S=\frac12c^{-1}\partial_v c$. Assume positive $\phi$ on $v>0$. Suppose the cone from a compact cut onward is a smooth outgoing congruence in Schwarzschild with every generator escaping to infinity, $R>0$. Suppose $b_\infty(x)=\lim_{v\to\infty}\phi/v$ is bounded below by $b_0>0$. Consider either of the following cuts.

1. A graph on an advanced Eddington–Finkelstein null surface $\nu=\nu_0$, with radial coordinates $R<r_0(x)\le CR$, $C>1$.
2. A graph on the past horizon strictly before the bifurcation sphere.

Let $\mu(x)$ be affine distance on the incoming null surface from this cut to the future horizon, using its future generator initially paired with $L=\partial_v$. In the second case the endpoint is the bifurcation sphere. Then the Killing energy $E(x)$ on each escaping geodesic satisfies
\[
 \int_{\mathbb S^2}\frac{b_\infty^2}{E^2}\,d\Omega_0=4\pi,\qquad
 \mu(x)\ge c_* RE(x),
 \qquad
 c_*=
 \begin{cases}
 \min(\frac12,\frac9{16C}) &\text{in case 1},\\
 1 &\text{in case 2}.
 \end{cases} \tag{60.1}
\]
In particular
\[
 \max_x\mu(x)\ge c_* R
   \left(\frac1{4\pi}\int b_\infty^2\,d\Omega_0\right)^{1/2},
 \qquad
 \frac{|\{\mu<\lambda c_*Rb_0\}|_{q_0}}{4\pi}\le\lambda^2 .
 \tag{60.2}
\]
A family of short strips of width $o(R)$ in this normalization cannot contain the full interval in either case.

**Proof of (60.1).** Use $D=1-R/r$ and metric
$-D\,d\nu^2+2d\nu\,dr+r^2q$ in the exterior. With $K=\partial_\nu$, $E=-\langle K,L\rangle=D L^\nu-L^r>0$. If $\ell^2=r^4|L^\omega|_q^2$ is the squared angular momentum, the null relation gives
\[
 (L^r)^2=E^2-D\ell^2/r^2 .
\]
Every escaping geodesic eventually crosses a large sphere with strictly positive radial derivative and no further turning. The scattering data depend smoothly on the labels. For detail, one may first choose a large common sphere beyond $3R/2$ and the initial cut. Each crossing is transversal since $D/r^2$ strictly decreases there and an escaping ray from the inside cannot turn there. Compactness and smooth dependence give a smooth crossing time and uniformly bounded impact parameters. Enlarge the sphere so $D\ell^2/(r^2E^2)<1/2$ thereafter. Integrating the outward radial equation yields
$r=Ev+O_{C^1_x}(1)$. Along the outward part, in retarded coordinates $u=\nu-2r_*$ with $\partial_r r_*=D^{-1}$,
\[
 \frac{du}{dr}=\frac1D\left(\frac E{\sqrt{E^2-D\ell^2/r^2}}-1\right).
\]
This and the angular velocity in the radial parameter are $O_{C^1_x}(r^{-2})$ at fixed $r$. For the angular statement the conserved rotation vector $\mathbf j$ gives
$\partial_r\omega=(\mathbf j\times\omega)/(r^2\sqrt{E^2-D\ell^2/r^2})$ in the ambient unit sphere. These integrable estimates also give $C^1_x$ limits at fixed $v$, since $\partial_x r=O(v)$. Write $A(x)$ for the angular limit. The retarded metric $-D\,du^2-2du\,dr+r^2q$ thus gives
\[
 v^{-2}\gamma(v,\cdot)\longrightarrow E^2 A^*q .
\]
Taking determinants shows $|\operatorname{Jac}_{q_0,q} A|=b_\infty^2/E^2>0$. The smooth local diffeomorphism $A$ from a compact sphere is a covering of the sphere, hence one-to-one. Integration proves the first equality. This argument permits a nonround limit conformal metric.

In case 1 the incoming normal is $-2\partial_r/L^\nu$ at the cut. Here $L^\nu>0$ since an ingoing radial ray does not escape. The field $\partial_r$ is affine on the $\nu$ surfaces. With $w=L^r/E$,
\[
 \mu=\tfrac12(r_0-R)L^\nu=\tfrac12 E r_0(1+w).
\]
For $w\ge0$ this is at least $ER/2$. An initially inward escaping ray must turn at or outside the photon sphere, so $r_0\ge 3R/2$ and $\ell^2/E^2\ge27R^2/4$ by the maximum of $D/r^2$. Hence $1+w\ge(1-w^2)/2\ge27DR^2/(8r_0^2)$, which implies (60.1). In case 2 use Kruskal coordinates $(U,V)$, $V=0$, $U<0$. There $K=-U\partial_U/(2R)$ and $\partial_U$ is affinely parametrized because the metric coefficient of $dU\,dV$ is constant along this horizon. For the future paired normal $h\partial_U$ we get $\mu=-U/h=ER$. The inequalities (60.2) follow directly from (60.1).

**Relation to the proposed topology.** Set $t=\log v$, $b=\phi/v$, $p=\phi'$, $F=vS$. Then
\[
 \dot b=p-b,\qquad \dot p=-\tfrac12 b\operatorname{tr}F^2 .
\]
For complete cones with positive area and vertex normalization, $0\le p\le b\le 1$ by concavity. If the reference $F$ has finite $\sup_x L^2_t$ norm and a sequence satisfies $\sup_x\|\Delta F(\cdot,x)\|_{L^2_t}\to0$ in a fixed tensor norm, Cauchy–Schwarz bounds $\sup_x\int|\Delta\operatorname{tr}F^2|\,dt$ by $o(1)$. The first equation gives $\sup_{s\le t}|\Delta b(s,x)|\le\sup_{s\le t}|\Delta p(s,x)|$ using the same vertex normalization. Gronwall in the second equation now gives uniform convergence of $b,p$, including their limits at infinity. Thus $\inf b_\infty>0$ for the reference implies a common $b_0>0$ for all close cones. This also follows under the stronger $L^2_t C^0_x$ condition. Merely integrated angular smallness requires a separate argument.

**Scope of the obstruction.** In case 1 the estimate concerns the prescribed incoming $\nu$ surface, and in case 2 the past horizon itself. We have not assumed an arbitrary incoming hypersurface is either one. The estimate is invariant under angular relabeling with the vertex metric transported, but an unbounded change in the affine normalization changes it. Replacing a short existence argument by a global one could overcome this obstruction.


## GF-061. A circularly polarized angular perturbation

**Assumptions and notation.** Work on a fixed interval $0<r_a<r_b$. Initially the outgoing data are round, $\gamma=\phi^2 c$, $\det c=\det q$ for the unit round $q$, $\phi(r_a)=r_a$, $p(r_a)=1$ where $p=\phi'$. Initially $z=0$, $N=-r_a q$. One may add a bounded smooth trace-free tensor $r_a W_0$ to $N$ there. The second incoming curvature can start at any smooth value permitted at the initial corner. Write $T=\operatorname{tr}_\gamma N$, $W=N-\frac12 T\gamma$. The affine outgoing vacuum constraints through $N$ are
\[
 \begin{aligned}
 \phi''&=-\tfrac18 \phi\operatorname{tr}((c^{-1}c')^2),&
 \theta&=2p/\phi,& \widehat X&=\tfrac12\phi^2 c',\\
 (\phi^2z)'&=-\tfrac12\operatorname{div}_c(\phi^2 c')+\phi\,dp-p\,d\phi ,\\
 (\phi^2T)'&=2(\operatorname{div}_c z+|z|_c^2-K_c+\Delta_c\log\phi),\\
 W'&=\tfrac12\theta W+(\widehat X,W)_\gamma\gamma
       -\tfrac12T\widehat X+\mathcal D_\gamma z+2(z\otimes z)^{\mathrm{tf}_\gamma}.
 \end{aligned} \tag{61.1}
\]
Here $\mathcal D_\gamma z=\nabla z+(\nabla z)^t-(\operatorname{div}z)\gamma$. These equations follow from the hierarchy in the bridge manuscript and the conformal Gauss formula. In particular the sign of $T\widehat X$ changes when passing from $N'$ to $W'$. This sign is used below.

Use an oriented orthonormal frame in a round chart, a real smooth phase $f$ with $df\ne0$ there and a real smooth amplitude $a$ compactly supported in the chart. Set $d_f=df$ and, identifying vectors, covectors, endomorphisms and forms by $q$ when using matrices, put
\[
 \begin{gathered}
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 P=\begin{pmatrix}\cos(n f)&\sin(n f)\\ \sin(n f)&-\cos(n f)\end{pmatrix},
 \qquad Q=JP,\qquad H=aP,\\
 \omega=P(d_f,d_f),\qquad \eta=Q(d_f,d_f),\qquad
 D_H=\operatorname{div}_q(qH),\qquad \mathcal J H=\operatorname{div}_q D_H .
 \end{gathered}
\]
Extend $H$ by zero. Let $b$ be a real nonzero smooth compact profile in $(r_a,r_b)$ satisfying $\int rb\,dr=0$. Define
\[
 c=q\exp(n^{-1}bH),\qquad
 g(r)=r^{-2}\int_{r_a}^r s^2 b'(s)\,ds .
 \tag{61.2}
\]
The scalar $g$ vanishes near both ends, $g'=b'-2g/r$. Thus
\[
 \int_{r_a}^r(g+b)\,ds=r(b-g),\qquad
 \int_{r_a}^r g(s)\frac{ds}s=\tfrac12(b-g).
 \tag{61.3}
\]
A finite sum of pulses with disjoint radial supports in disjoint open intervals is allowed. We then impose the moment separately in each such interval.

Write $O_{\rm osc}(n^k)$ for estimates $C_{j,l}n^{k+j}$ after $j$ angular and $l$ radial derivatives for each fixed $j,l$. Write $O_{\rm sm}(n^k)$ when there is no loss with angular derivatives. Constants depend on the fixed profiles and the interval, and are uniform in $n\ge1$ for sufficiently large $n$.

**Conclusion.** For a single pulse, uniformly throughout the interval,
\[
 \begin{aligned}
 \phi-r,\ p-1&=O_{\rm sm}(n^{-2}),\\
 z&=-\tfrac{g}{2n}D_H+O_{\rm osc}(n^{-2}),\\
 \phi^2 T&=-2r-\tfrac{r(b-g)}{n}\mathcal J H+
           \tfrac12 a^2|d_f|^2\int_{r_a}^r g^2(s)\,ds+O_{\rm osc}(n^{-1}),\\
 W^{\circ}/r&=W_0-\tfrac{b-g}{4n}\mathcal D_qD_H+O_{\rm osc}(1).
 \end{aligned} \tag{61.4}
\]
Here $\circ$ denotes the $q$-trace-free part. At the endpoint the sharper statement is
\[
 \begin{aligned}
 z_b&=O_{\rm osc}(n^{-2}),\\
 (\phi^2 T)_b&=-2r_b+\tfrac12 a^2|d_f|^2 I+O_{\rm osc}(n^{-1}),\\
 W_b/r_b&=W_0+\tfrac14 a^2
       (2d_f\otimes d_f-|d_f|^2q)J_b+O_{\rm osc}(n^{-1}),\\
 I&=\int_{r_a}^{r_b}g^2\,dr,\qquad J_b=\int_{r_a}^{r_b}g^2\frac{dr}{r}.
 \end{aligned} \tag{61.5}
\]
With finitely many pulses the displayed endpoint increments add. In the interior formulas the linear terms add and the integrals run over the corresponding pulse. The bounded remainder for $W^\circ/r$ can include all accumulated quadratic terms.

### Proof of (61.4) through the trace

We have $P^2=Q^2=I_2$, $PQ=-J$, $QP=J$, and $\partial_{nf}P=Q$. The optical potential is exactly $a^2(b')^2/(4n^2)$ since $c^{-1}c'=b'H/n$. Ordinary differential estimates give the first assertion of (61.4). The equal-volume identity
\[
 \operatorname{div}_c(\phi^2 c')
 =\tfrac{b'}n\operatorname{div}_q(\phi^2 qH)
  -\tfrac{\phi^2bb'}{4n^2}\,d\operatorname{tr}H^2
 \tag{61.6}
\]
is exact. Indeed the connection difference on the contracted upper slot is zero and its lower-slot contraction with $H$ gives $\tfrac12\operatorname{tr}(Hc^{-1}\nabla^q c)$. Differentiating the exponential under the trace, $H$ commutes past it, giving $\frac{b}{4n}d\operatorname{tr}H^2$. Since $\operatorname{tr}H^2=2a^2$ is slow and $D_H=na Qd_f+O_{\rm osc}(1)$, integration proves the torsion estimate. In particular
\[
 \nabla^q z=\tfrac{nag}2\,d_f\otimes(Pd_f)+O_{\rm osc}(1),\qquad
 \mathcal J H=-n^2a\omega+O_{\rm osc}(n).
 \tag{61.7}
\]

For the trace, the three relevant estimates are
\[
 \begin{aligned}
 \operatorname{div}_c z&=-\tfrac g{2n}\mathcal J H+O_{\rm osc}(n^{-1}),\\
 |z|_c^2&=\tfrac14a^2g^2|d_f|^2+O_{\rm osc}(n^{-1}),\\
 K_c&=1+\tfrac b{2n}\mathcal J H+O_{\rm osc}(n^{-1}).
 \end{aligned} \tag{61.8}
\]
In the first use $\operatorname{div}_c z=\operatorname{div}_q(c^{-1}z)$. The potential order-one correction is the divergence of
\[
 \tfrac{bg}{2n^2} H D_H=-\tfrac{a^2bg}{2n}Jd_f+O_{\rm osc}(n^{-2}).
\]
The leading term is slow, so its divergence is $O_{\rm sm}(n^{-1})$. The second estimate follows from orthogonality of $Q$.

For the last estimate use $q$-normal coordinates at the point. The determinant of $c$ is one there with zero first derivatives. For $c_{11}=E_1,c_{12}=F_1,c_{22}=G_1$, Brioschi's formula at the point gives
\[
 K_c=-\tfrac12(G_{1,11}+E_{1,22}-2F_{1,12})
 -\tfrac14\det
 \begin{pmatrix}
 E_1&E_{1,1}&E_{1,2}\\ F_1&F_{1,1}&F_{1,2}\\G_1&G_{1,1}&G_{1,2}
 \end{pmatrix}.
\]
The last two columns in the determinant are proportional at leading order, since $\nabla^q_i c=ab(d_f)_i qQ+O_{\rm osc}(n^{-1})$. The determinant is $O_{\rm osc}(n^{-1})$. Expanding the metric gives
\[
 c=q+(b/n)qH+\tfrac{b^2a^2}{2n^2}q+O_{\rm osc}(n^{-3}).
\]
The quadratic term is slow. The linear term contributes $(b/2n)\mathcal JH$ up to $O_{\rm osc}(n^{-1})$ using the trace-free identity and changing ordinary to covariant second derivatives. The background contributes one. All estimates persist with derivatives by choosing the normal coordinates smoothly with center in each of finitely many smaller charts, or by converting the formulas to $q$-covariant derivatives at the center. This proves (61.8). As $\Delta_c\log\phi=O_{\rm osc}(n^{-2})$, integration of (61.1) using (61.3) now gives the trace formula.


### Remaining interrupted notes, pending independent verification

The task was reassigned during drafting. The following is a record of the calculations to be checked before use.

Project the $W$ equation to $q$-trace-free tensors. Gronwall gives $W=O_{\rm osc}(n)$ and $\operatorname{tr}_q W=O_{\rm osc}(1)$ by $\operatorname{tr}_c W=0$. The second term projects to $O_{\rm osc}(1/n)$. With $\xi=d_f$, the leading connection difference is
$C^k_{ij}=ab(\xi_i Q_j{}^k+\xi_jQ_i{}^k-\xi^k Q_{ij})/2+O_{\rm osc}(1/n)$.
The projected $-2Cz$ term is $a^2bg(2\xi\xi^t-q|\xi|^2-\eta Q)/2=a^2bg\,\omega P/2$. This cancels the projected trace correction $-\gamma^\circ\operatorname{div}_\gamma z$. Thus $(\mathcal D_\gamma z)^\circ=-(g/2n)\mathcal D_qD_H+O_{\rm osc}(1/n)$. The two remaining quadratic terms are
\[
 -\tfrac12T\widehat X^\circ=-\tfrac14a^2r b'(b-g)\omega P+O_{\rm osc}(n^{-1}),
 \qquad
 2((z\otimes z)^{\mathrm{tf}_\gamma})^\circ=
 \tfrac14a^2g^2(-\omega P+\eta Q)+O_{\rm osc}(n^{-1}).
\]
Divide by $r$ and integrate using (61.3) and $\int b'(b-g)=-2\int g^2/r$. The combined quadratic term in $W/r$ is
$a^2 J_b(\omega P+\eta Q)/4$ as asserted in (61.5). Terms from earlier disjoint pulses in $z$ are $O_{\rm osc}(n^{-2})$ so negligible to this order.

**GF-062.** For $W_0=0$ use paired isothermal angular gradients on each chart with disjoint radial pulse pairs and amplitudes satisfying $a_1^2J_{b_1}=a_2^2J_{b_2}$ and $\sum_i a_i^2|df_i|^2 I_i=4R\psi^2$ in the pair, with $\sum_{\rm charts}\psi^2=1$ and smooth compactly supported real weights. Since gradients are orthogonal of equal length, $W_b=O_{\rm osc}(1/n)$ and $\phi_b^2T_b=-2(r_b-R)+O_{\rm osc}(1/n)$. This yields the Schwarzschild first incoming form to uniform $O(1/n)$ at positive outgoing expansion. Meanwhile $c-q$, radial total variation and $r S$ in $L^2_{\log r}C^0_x$ are $O(1/n)$. This controls no angular derivatives of the endpoint errors.

**GF-063 (proposal only).** To include fixed $W_0$ use multiple angular orientations, placing pulses early to make $J_b/I$ large while keeping the same total trace budget. A smooth asymptotically round cone permits a recut by the outgoing area factor $\alpha v+\beta$ so $p=1$ there. One should verify transport of all initial fields under that recut before using this extension.

**GF-064.** For a nonzero pulse, $T=n a(b-g)\omega/r+O(1)$ on the pulse. There is a cut with $b-g\ne0$ by (61.3) and nonzero $b$. On an open chart $a\ne0$, $df\ne0$, one can choose angular points so $T\le-c n$ for large $n$, since $\omega$ oscillates with extrema approaching $\pm|df|^2$. Incoming Raychaudhuri gives a focal point or loss of the regular congruence by affine time $2/(cn)$ on such a generator if continued that far. This obstructs smooth radius-size double-null coverage from the entire displayed foliation. One must allow caustics or change foliation to bypass this issue. It does not obstruct other geometric developments.

Unresolved issues include incoming curvature matching, control in the interior and realization of the full Schwarzschild end. The next-order high frequency curvature equation may require an additional radial moment $\int b/r^2=0$ even to cancel its leading linear term. No estimate of its quadratic terms is asserted.

