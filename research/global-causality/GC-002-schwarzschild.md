# GC-002. Escape, caustics and affine completeness in the exact end

**Status.** Proved, conditional only on the stated endpoint cut and on retaining its Schwarzschild future exterior. This is a calculation in Schwarzschild. GC-003 below treats the first variation at a regular vertex.

**Convention.** In advanced Eddington–Finkelstein coordinates let
\[
 g=-f\,d\nu^2+2\,d\nu\,dr+r^2 q,\quad f=1-r_h/r,\quad r_h=2M>0 ,
\]
where $q$ is the unit round metric. Set $\rho=r/r_h$. The comparison of affine lengths uses the transverse normalization in Rodnianski and Shlapentokh-Rothman, arXiv:1912.08478v2, Definition 1.1, p. 3.

## Statement

Prescribe the sphere $\{\nu=\nu_0,r=r_0(\theta)\}$ with $1<\rho_0=r_0/r_h\le 2$. Let $L$ be its outgoing null generator with $L^\nu=c(\theta)>0$, extended affinely, and let $s_0(\theta)$ be the initial value of its affine parameter $s$. The functions are smooth or finitely differentiable to the orders used. Define
\[
 E=\tfrac c2(f(r_0)+|dr_0|_q^2/r_0^2),\qquad
 B=-\frac{c\,\nabla_q r_0}{E r_h}.
\]
Assume $|dr_0|^2/r_0^2<f(r_0)$. If $\|B\|_{C^1(S^2)}$ is sufficiently small and $\|\rho_0\|_{C^1}$ bounded, the outward null congruence is an embedded complete null end without focal points. Its cuts at constant $r$ are asymptotically round up to an angular diffeomorphism, in the sense $r^{-2}\gamma\to \omega_\infty^*q$. It is smooth to conformal infinity for smooth data. Any spacetime containing the future Schwarzschild exterior of this end, for $\nu\ge\nu_0$, satisfies the affine lower bound in Definition 1.1 for this end.

In particular suppose at fixed $M$ that
\[
 r_0=r_h+\lambda a(\theta)+o_{C^2}(\lambda),\qquad a>0,\qquad\lambda\downarrow0.
\]
Then $B\to-2\nabla_q\log a$ in $C^1$. This proves the assertion when $\|\nabla_q\log a\|_{C^1}$ is small, in particular for constant $a$. Positivity of $a$ alone is insufficient.

## Proof

Nullity and orthogonality give
\[
 L^r=\tfrac c2(f-|dr_0|^2/r_0^2),\qquad L^\theta=-c r_0^{-2}\nabla_q r_0.
\]
The conserved Killing energy is $-g(L,\partial_\nu)=E$, and the angular momentum vector $r^2 L^\theta$ is parallel along the projected curve in $S^2$. The geodesic equations imply
\[
 \frac{dr}{ds}=E w,\qquad
 w=\left(1-\frac{(1-\rho^{-1})|B|_q^2}{\rho^2}\right)^{1/2},
 \qquad \frac{d\nu}{ds}=\frac{E(1+w)}f .
\]
Here the outgoing sign holds initially when $|dr_0|^2/r_0^2<f$, as assumed. It holds for the displayed small-$\lambda$ family. The maximum of $(1-\rho^{-1})/\rho^2$ on $[1,\infty)$ is $4/27$. Consequently $|B|<3\sqrt3/2$ suffices for escape and implies a positive lower bound for $w$ by compactness. If $|B|>3\sqrt3/2$ and the cut starts below the photon sphere, an initially outward ray instead reaches a turning point. The small-gradient condition controls focusing as well as escape.

Writing $\exp^q$ for the spherical exponential, the map to angles at fixed $r$ is
\[
 \omega(\rho,\theta)=\exp^q_{\theta}
 \left(B(\theta)\int_{\rho_0(\theta)}^\rho \frac{dx}{x^2 w(x,\theta)}\right).
\]
For each $\rho\ge1$ this formula extends to all initial angles by using a signed integral when $\rho<\rho_0(\theta)$. The argument of the exponential is bounded in $C^1$ uniformly by $C\|B\|_{C^1}$, by differentiating the integral. Thus each map is a diffeomorphism, since it is a local diffeomorphism homotopic to the identity on a compact sphere. Using $r$ as parameter now proves injectivity and immersion of the full hypersurface. The null generators remain orthogonal to the angular variations by the first variation of null geodesics. Hence the induced metric is positive on all transverse cuts.

At constant $r$, orthogonality gives $E\,d_\theta\nu=r^2q(L^\theta,d_\theta\omega)$ and in particular $|d_\theta\nu|\le C r_h\|B\|_\infty$. More precisely $r_h^{-1}d_\theta\nu$ is the pairing of the parallel translate of $B$ with $d_\theta\omega$. Thus
\[
 \gamma=r^2\omega^*q-f(d_\theta\nu)^2,\qquad
 r^{-2}\gamma\longrightarrow \omega_\infty^*q.
\]
This convergence has all angular derivatives supplied by the formula, with error $O(\rho^{-1})$. In outgoing Eddington–Finkelstein coordinates $\nu-2r_*$, where $dr_*/dr=1/f$, the retarded coordinate has radial derivative $f^{-1}(w^{-1}-1)=O(\rho^{-2})$. The angular and retarded integrals defining the hypersurface are smooth at $\rho^{-1}=0$ to the available orders.

For future null completeness fix one such end. Constants can depend on it. For large affine $s$, $r(s,\theta)\simeq s$ uniformly, since $0<\min E\le\max E<\infty$ and $w$ is bounded below. Differentiating
\[
 E(s-s_0)=r_h\int_{\rho_0}^{\rho}\frac{dx}{w(x,\theta)}
\]
shows $|d_\theta r|_{s}\le C r$. The angular derivatives of the Schwarzschild time $t=\nu-r_*$ on constant-$s$ cuts are also $O(r)$ by the preceding estimate at fixed radius and $dt/dr=1/(fw)$. The induced metric on such cuts, in generator labels, is the constant-$r$ metric evaluated at $r(s,\theta)$, since differentiating the parameter only adds multiples of a null generator orthogonal to the hypersurface. It is uniformly comparable with $r^2q$ for $s\gg 1$.

In a static orthonormal tetrad with unit future time vector $e_0=f^{-1/2}\partial_t$, write $L=\ell(e_0+n)$ with $\ell=E/\sqrt f$ and $n$ unit spatial. A cut tangent has the form $\tau(e_0+n)+w_0$ with $w_0\perp n$ spatial. The linear map $w_0\mapsto\tau$ has uniformly bounded norm by the preceding tangent estimates. Write it as $w_0\mapsto z\cdot w_0$. The future incoming normal with scalar product $-2$ with $L$ is
\[
 \bar L=\ell^{-1}\left((1+|z|^2)e_0+(-1+|z|^2)n+2z\right).
\]
Its conserved Schwarzschild energy is uniformly bounded. Hence the subsequent incoming null geodesic satisfies $|dr/ds_{\rm in}|\le C$ while $r>r_h$. It requires at least $r(s,\theta)/(2C)$ affine time to reach half its initial radius. It cannot exit through the outgoing initial hypersurface in the past direction, and $\nu$ is nondecreasing. Regularity of the retained Schwarzschild region gives this much existence even if the ray never reaches half-radius. The lower bound tends to infinity uniformly in the angle, as required. $\square$

**Domain detail.** In the application the escaping hypersurface bounds the past of the retained exterior on its outer side. Near its starting cut the other past boundary is on $\nu=\nu_0$. One can see the sign globally by fixing $\nu>\nu_0$. For the small graphs above each ray has strictly increasing $\nu$, and the projection to angles is invertible at fixed $\nu$. Indeed at fixed $\nu$, the variation of $r$ in the formula for $\omega$ contributes a derivative of norm at most $C\|B\|_\infty^2$: the variation at fixed $r$ of $\nu$ is bounded by $Cr_h\|B\|_\infty$, whereas $\partial_r\nu=(1+w)/(fw)$ and $|\partial_r\omega|\le C\|B\|_\infty/r_h$. Thus the cone is a graph $r=\mathfrak r(\nu,\omega)$ and the portion $r_h<r\le\mathfrak r$ stays to its future by the null barrier inequality along future causal curves. For a direct proof, parameterize curves with $d\nu>0$ by $\nu$. Causality yields $2r'\le f-r^2|\omega'|^2$. The eikonal graph equation is $2\partial_\nu\mathfrak r=f(\mathfrak r)+|\nabla\mathfrak r|^2/\mathfrak r^2$. Completing the square in $\omega'$ gives $(r-\mathfrak r)'\le C|r-\mathfrak r|$ locally, so the positive part remains zero. Segments with $d\nu=0$ are ingoing radial segments and decrease $r$.

**Control of free data at infinity.** Suppose the quantities $D^i B$ for $0\le i\le k+1$ tend uniformly to zero in a family, the analogous derivatives of $\rho_0$ are bounded, and $D^j\log E$, $(E/r_h)D^j s_0$ are bounded for $1\le j\le k$. Let $\epsilon_B=\|B\|_{C^{k+1}}$. Then for the conformal representative $h=(\det_q\gamma)^{-1/2}\gamma$, in generator labels,
\[
 \|h-q\|_{C^k_\theta}\le C\epsilon_B,\qquad
 \|D^i\partial_s h(s,\theta)\|\le C\epsilon_B \frac{E(\theta)}{r_h\rho(s,\theta)^2},
 \quad 0\le i\le k .
\]
Here the generator labels are the angles of the starting cut. A fixed relabeling pulls back the estimates with its bounded angular derivatives. To verify the bounds, first work at fixed $\rho$ and differentiate the integral formula for $\omega$. Each angular derivative through order $k+1$ of the displacement is $O(\epsilon_B)$, and the first $\rho$ derivative gains $\rho^{-2}$. Higher $\rho$ derivatives gain one further inverse power per derivative. The formula for $d_\theta\nu$ gives the same estimates after dividing by $r_h$ and allowing one fewer angular derivative. The rescaled metric has these bounds and stays close to $q$, so the same holds after determinant normalization. At fixed $s$, differentiation of the implicit affine integral gives $|D^j\rho|\le C_j\rho$ inductively for $1\le j\le k$. Since $\partial_s=(E w/r_h)\partial_\rho$ the bounds follow. In particular the supremum over angular labels of the generator-by-generator $L^1_s$ norm of these derivatives is $O(\epsilon_B)$, and the supremum of their $L^2_s$ norms is $O(\epsilon_B\sqrt{\max E/r_h})$. When both $s_0$ and $E$ are common constants the corresponding $L^p_s C^k_\theta$ estimates are immediate. If the initial affine offsets vary, the same estimates on the entire common tail follow from a uniform bound on $\max E/\min E$ and on $(\max E/r_h)\operatorname{osc}s_0$. No bound for the radiated energy weighted by physical area or for ADM mass follows.
