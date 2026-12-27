# MS-1. Filling a small spacelike puncture with inexact exterior matching

**Status.** Proof for the local constraint problem. This argument does not give a development estimate. It does not rely on a gluing theorem or any earlier manuscript claim.

Fix an integer $k\ge2$, $0<\alpha<1$, $0<d<1$. Work on the Euclidean ball $0<|x|<4$ in three dimensions. Suppose that a positive metric $g$ and a symmetric tensor $K$ solve the vacuum constraints there and for every $0<r<2$ on $1/2<|y|<2$ satisfy
\[
 \|g(ry)-e\|_{C^{k+2,\alpha}_y}+
 \|rK(ry)\|_{C^{k+1,\alpha}_y}\le\varepsilon .
\]
Here and below pullback component notation means evaluating the Cartesian entries. Use a smaller outer ball, say $|x|<1$. For sufficiently small $\varepsilon$ independent of $0<a<1/16$ there are vacuum data $(g_a,K_a)$ on that ball, including the centre, of regularity $C^{k+2,\alpha}\times C^{k+1,\alpha}$. The same upper bound holds up to a fixed constant on all scales $a\le r<1/2$, with the ball $|y|<2$ in place of the annulus at $r=a$. On scales $4a\le r<1/2$ the difference from the original pair has the same bound times $(a/r)^d$. Smooth original data admit smooth fillings with these bounds.

**Proof.** Use the constraints
\[
 \Phi(g,K)=(R_g+(\mathrm{tr}_g K)^2-|K|_g^2,\quad
 \operatorname{div}_g K-d_x\mathrm{tr}_g K)
\]
with Cartesian covariant components in the second row. For a symmetric covariant tensor $U$, put $P U= U-\tfrac12(\mathrm{tr}_e U)e$. Then $P U-\mathrm{tr}_e(P U)e=U$. At $(e,0)$ the derivative applied to $(P U,P V)$ is $(\partial_i\partial_j U_{ij},\partial_jV_{ij})$. Set
\[
 {\cal A}(h,X)=(P(he),\,P(\partial_i X_j+\partial_j X_i-\operatorname{div}_e X\,e_{ij})) .
\]
Consequently $D\Phi_{(e,0)}{\cal A}(h,X)=(\Delta h,\Delta X)$, with $\Delta=\sum\partial_i^2$ acting componentwise.

Let $\rho=a+|x|$. Use the norm
\[
 \|H\|_{j,\alpha,\delta}
 =\sup_x\rho(x)^\delta
    \|H(x+\rho(x)y)\|_{C^{j,\alpha}(|y|<1/8)}
\]
on all of $\mathbb R^3$. Vector and tensor norms sum components. The Newton potential $\mathcal N f=-\int f(y)/(4\pi|x-y|)\,dy$ satisfies
\[
 \|\mathcal N f\|_{k+2,\alpha,d}\le C\|f\|_{k,\alpha,d+2}.
\]
Indeed the near region $|x-y|\le \rho(x)/2$ contributes at most $C\rho(x)^{-d}$ for unit right-hand norm, by comparable weights. The remaining part with $|y|\le 3\rho(x)$ costs at most $C\rho(x)^{-1}\int_0^{3\rho(x)}s^{-d}\,ds$ and the rest costs $C\int_{3\rho(x)}^\infty s^{-1-d}\,ds$. The interior Schauder estimate for the Euclidean Laplacian on scaled balls of radii $1/4$ and $1/8$ proves the derivative bound, since each enlarged ball is covered by a bounded number of norm balls with comparable weights. The potential solves the equation distributionally by the Euclidean fundamental solution and is classical by that estimate.

Cut off $(g-e,K)$ to zero on $|x|<a$, keep it on $2a<|x|<2$, cut to zero again before $|x|=3$, and denote the resulting pair including the Euclidean background by $D$. All cutoffs have bounded scaled derivatives, so $\|D_g-e\|_{k+2,\alpha,0}+\|D_K\|_{k+1,\alpha,1}\le C\varepsilon$. Choose a smooth scalar cutoff $\xi=1$ on $|x|<1$ supported inside $|x|<3/2$. Then $\xi\Phi(D)$ is supported in the small annulus and has norm at most $C\varepsilon a^d$ with indices $(k,\alpha,d+2)$.

Put $G=(h,X)$, $B(G)=\Phi(D+\mathcal A G)-\Phi(D)-\Delta G$. Seek a fixed point of
\[
 G=-\mathcal N\{\xi(\Phi(D)+B(G))\} .
\]
On the ball $\|G\|_{k+2,\alpha,d}\le M\varepsilon a^d$, the scaled $C^{k+2,\alpha}$ norm of $G$ at $x$ is bounded by $M\varepsilon(a/\rho)^d$. In particular the perturbed metrics stay uniformly positive when $(1+M)\varepsilon$ is small. For $G_1,G_2$ in this ball the difference $\xi(B(G_1)-B(G_2))$ has norm at most
\[
 C(1+M)\varepsilon\|G_1-G_2\|_{k+2,\alpha,d}
 \qquad\text{at indices }(k,\alpha,d+2).
\]
To see the scale in this estimate, dilate to the norm ball, replace $K$ by $\rho K$ and each derivative by $\rho\partial$. Each constraint acquires the common factor $\rho^2$ and $\mathcal A$ has the same form in the rescaled pair. The rescaled expressions are smooth maps with bounded second derivatives on a fixed small ball by the Hölder algebra estimate, the inverse matrix formula and the displayed two-derivative count. Subtracting the derivative at flat data gives the displayed Lipschitz estimate. The outer cutoff has bounded scaled derivatives. Taking $M$ larger than twice the product of the linear constants and $\varepsilon$ sufficiently small gives a contraction to the ball. The fixed point solves $\Phi(D+\mathcal A G)=0$ on $|x|<1$. On each scaled ball the difference from $D$ costs at most $CM\varepsilon(a/\rho)^d$ in the indicated data norms. Finite covers of the rescaled sets give the claim. If the original data are smooth, the fixed point solves a uniformly elliptic quasilinear system with smooth dependence on the unknowns and first derivatives on compact subsets of the smaller ball. Its principal part is a uniformly small perturbation of the diagonal Laplacian, because the scalar row has second derivatives of $h$ only and the vector row has second derivatives of $X$ only. Interior difference quotients followed by the Schauder estimate upgrade regularity one derivative at a time. $\square$

**Scope.** The construction repairs only a spatial ball. It changes data outside the puncture and has no conclusion about the mass or end of any completion. For the RSR application the hypotheses on the original punctured ball need a separate proof.

