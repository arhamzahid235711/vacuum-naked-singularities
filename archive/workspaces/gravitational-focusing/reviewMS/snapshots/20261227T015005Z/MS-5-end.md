# MS-5e–g. A complete end from a regular compactified slab

**Scope.** This implication is separate from existence, traces and convergence. The input is a smooth *individual* vacuum solution with quantitative bounds only near a spacelike ball extending to the conformal boundary. It is enough to establish physical affine completeness of the incoming normals used in RSR Definition 1.1. The argument gives infinite physical affine length for all future null geodesics of the constructed interior. This is a research proof subject to a new audit. The frozen baseline review does not apply.

## MS-5e. A cut behind the front

Normalize the joining incoming cone to $v=1$. On the inside use the regular and annular coordinates of MS-2h, $t=Y^0,\ \mathbf r=\mathbf Y$ and $t=u+v,\ r=v-u$ in their common annulus. Outside use
\[
 x=1-1/v,\qquad \Omega=1-x,\qquad \bar g=\Omega^2 g ,
\]
and incoming affine coordinate $u$ with outgoing front at zero. Keep the same $u,v,\omega$ across the join in the regular region. The model is Minkowski with time $t$ and radius $r$, and outside its compactified metric is
\[
 \bar g_0=-4\,du\,dx+(1-u\Omega)^2 q.
\]
Assume a regular neighborhood of $t=1.1$ up to $v=1$ on the inside, and a slab reaching $x=1$ on the outside for $0.04\le u\le0.13$. Assume that in these regions the inner physical metric and outer $\bar g$ differ from their models by at most $\nu$ in $C^{12}$ in fixed Cartesian or regular angular charts, and that the outer $\Omega^{-1}\bar C_{abcd}$ is at most $\nu$ in $C^{10}$, extending smoothly to $x=1$. Here $\bar C$ denotes the Weyl tensor with all indices down. We need smallness in finite order only. Smoothness can depend on the individual solution. In the compact central part, continue the differentiated Jacobi argument of MS-2h through order 12 with a reserve of curvature derivatives. No derivative across $u=0$ occurs in these assumptions.

Take a fixed smooth cutoff $0\le\chi\le1$, one near zero and zero for $x\ge.02$, and set
\[
 A(x)=.1-\int_0^x\left(.02+\chi(s)((1-s)^{-2}-.02)\right)\,ds .
\]
Then $.05<A\le.1,\ A'\le-.02$. The cut $K$ is $t=1.1$ inside and $u=A(x)$ outside. Near $x=0$ the two expressions agree identically. In the model its induced metric on the outside is $-4A'\,dx^2+(1-A\Omega)^2q$. Thus the whole closed ball with boundary at $x=1$ is uniformly spacelike for small $\nu$. Use the original angular labels on a fixed overlap and pull the outer labels back to them. A small smooth change of angle labels on the overlap can be extended to the outside by cutting it off in exponential coordinates of the round sphere. The shifted $u$ is fixed geometrically by the same front and $N=-2\nabla_g v$ on the overlap, so the two choices of $u$ agree exactly.

Use
\[
 T=\arctan(2v)+\arctan(2u),\quad
 \rho=\arctan(2v)-\arctan(2u),\quad
 \Theta_0=\cos T+\cos\rho.
\]
On the ball inside use $2v=t+r,\ 2u=t-r$ with the regular Cartesian coordinates. The transformation is regular even at the centre, since $T$ is even and $\rho$ odd in $r$ with $\partial_r\rho>0$ there. On the outside $\arctan(2v)=\pi/2-\arctan(\Omega/2)$ and
\[
 \Theta_0/\Omega=2\big[(1+4u^2)(4+\Omega^2)\big]^{-1/2}.
\]
It follows that $G_*=\Theta_0^2 g$ and $d_*=\Theta_0^{-1}C[G_*]$ are smooth up to the cut's edge. In these coordinates $G_*$ is $O(\nu)$ in $C^{12}$ from the cylinder $G_0=-dT^2+q_{\mathbb S^3}$, and $d_*=O(\nu)$ in $C^{10}$. For the last claim use conformal covariance with all indices down, giving $d_*=(\Theta_0/\Omega)\Omega^{-1}\bar C$ in the outer chart. The boundary has $\Theta_0=0$, $d\Theta_0\ne0$, and the gradient of $\Theta_0$ is a future null generator of the boundary for $G_*$ by the optical construction. It points into the future of the ball, spatially inward in the cylinder model. The graph $T=H(\rho)$ of $K$ has $|H'|<1$ with a fixed margin by spacelikeness and compactness. Indeed $\rho$ strictly increases towards its edge by the formulas on both pieces. Extend $H$ to a smooth graph over $\mathbb S^3$ preserving this strict margin up to a factor two, by continuing its derivative on a short interval and then cutting that derivative off to zero. Denote the full graph by $\Sigma$ and put $\tau=T-H$.

## MS-5f. Future of the ball

We give the propagation argument so that the precise data needed at the conformal boundary are visible. It is the finite conformal evolution method underlying hyperboloidal stability. Use the necessary wave equations of T.-T. Paetz, [arXiv:1306.6204](https://arxiv.org/abs/1306.6204), §3.1, (3.11)–(3.15), with vacuum cosmological constant zero, scalar curvature gauge $R=6$, target metric $G_0$ and wave map source $W=0$. We do not apply the characteristic sufficiency theorem there to spacelike data.

Here are the fields and the precise use of that calculation. For a vacuum physical metric $\widetilde g$ in dimension four and $G=\Theta^2\widetilde g$, write $P=\operatorname{Schouten}[G]$, $d=\Theta^{-1}C[G]$ in the index order of the cited equations, and $s=\tfrac14\Box_G\Theta+\tfrac1{24}R[G]\Theta$. The field identities include
\[
 \nabla^2\Theta=-\Theta P+sG,\qquad
 |d\Theta|_G^2=2\Theta s,\qquad
 \nabla s=-P(\nabla\Theta,\cdot).
 \tag{E1}
\]
They follow from the conformal Ricci formula and its divergence. The rescaled Weyl tensor satisfies the source-free divergence equation and the Cotton equation is sourced by $d$ contracted with $d\Theta$. Taking a divergence of Cotton produces (3.2), the divergence of the $s$ equation gives (3.3) and the trace gives (3.4). In four dimensions Hodge duality on the Weyl slots turns the divergence into the curl identity (3.6). Taking another divergence gives (3.7) after commuting derivatives and substituting $Riem=\Theta d+G\owedge P$. These operations are regular, including at zeros of $\Theta$. For a reduced system one may use the unsimplified polynomial (3.7) for $d$ in place of (3.8) before reduction. In wave map gauge subtract $G_{\lambda(\mu}\widehat\nabla_{\nu)}H^\lambda$ from Ricci, where $H^\lambda=G^{ab}(\Gamma^\lambda_{ab}-\widehat\Gamma^\lambda_{ab})$ and hats use $G_0$. Replace each tensor wave operator by the reduced one of §3.1. Specifically the second derivatives of the metric acting on a covariant slot $\lambda$ have the form $(R_\lambda{}^\sigma-\partial_\lambda(G^{ab}\Gamma^\sigma_{ab}))$ times the tensor with that slot replaced by $\sigma$, up to first derivatives of the metric and lower terms. Substitute $2P_\lambda{}^\sigma+\delta_\lambda{}^\sigma$ and $G^{ab}\widehat\Gamma^\sigma_{ab}$ for Ricci and the contracted connection in this expression, equivalently using the tensorial reduction in that section. This is an identity on genuine solutions in the gauge. The principal operators are now scalar $G^{ab}\partial_a\partial_b$ on each component with smooth right sides involving at most first derivatives. One may work on all tensors with $P$ symmetric, symmetrizing its right side off the constrained set. No division by $\Theta$ occurs in this reduced problem.

