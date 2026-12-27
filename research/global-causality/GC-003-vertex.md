# GC-003. The original regular vertex and the cut variation

**Status.** The original vertex and conditional first variation are proved. The required regularity of a *new* past extension is a separate question.

**Source.** Y. Shlapentokh-Rothman, *Naked Singularities for the Einstein Vacuum Equations: The Interior Solution*, arXiv:2204.09891v1, Theorem 1.1(2)–(4), Theorem 1.3, §17.0.2, eqs. (601)–(609), Lemmas 17.2–17.4, Theorem 18.1 and eq. (680), checked against the PDF.

## Original cone

Use the interior angular coordinates before the fixed relabeling in §18. The transformations $t=u+v$, $r=v-u$, $(x,y,z)=r n(\theta)$ make the portion $u=-1,\ -1<v<0$ approach the common axis point $p=(-2,0,0,0)$. In the Lipschitz Cartesian metric of Lemma 17.2 the metric at $p$ is Minkowski. The wave map $\xi$ of Lemma 17.3 is a $C^1$ local diffeomorphism there by its $W^{2,p}$ bound on a dilation section, $p>3$, and homogeneity. The metric is smooth in $\xi$ by Lemma 17.4. These assertions concern a neighborhood of $p$ and do not require the polar chart to be regular on the axis.

The affinely parametrized null generator is $L=\Omega^{-2}\partial_v$ in the original double-null coordinates. This follows from $L=-2g^{-1}(du,\cdot)$, or directly by differentiating the optical equation. For fixed generator label, $\Omega\to 1$ by (605), and the initial velocity in Cartesian coordinates tends to $(1,n)$. Thus in wave coordinates its limit is $(d\xi)_p(1,n)$. Every such curve extends as a smooth null geodesic through the common point by the smooth geodesic ODE, with these initial values. The velocity map covers exactly the sphere $g(L,T)=-1$ for $T=(d\xi)_p(1,0,0,0)$. Thus the initial cone is the ordinary null exponential cone near the vertex, and varying the vertex along the timelike curve with initial velocity $-T$ corresponds to a unit shift to the past. In the lapse-renormalized coordinates of the interior solution $L=\partial_{\hat v}$, although the additive origin of $\hat v$ can depend on angle. Relabeling the generators by a sphere diffeomorphism does not change their affine normalization.

## First variation at a Schwarzschild attachment

Let $N$ be this cone extended to the horizon of the exact end of GC-002. Suppose a differentiable family of regular light cones from $p_\lambda$, $p_0=p$, $\dot p_0=-T$, intersects $\nu=\nu_0$ in graphs $r_\lambda(\theta)$ with this dependence differentiable into $C^k$ near $\lambda=0$. The assumption may also be formulated as a one-sided limit through exterior cones. Write $L=A(\theta)\partial_\nu$ on the cut of the horizon $\{r=r_h\}$, where $L$ is affinely transported from the normalization above.

For a variation vector $J$ of the geodesic family, $g(L,J)$ is constant since $\nabla_L L=0$ and $g(L,\nabla_J L)=0$. Varying the affine parameter at the terminal cut adds a multiple of $L$, and relabeling at the terminal cut adds a tangent to the cut, both orthogonal to $L$. Consequently
\[
 A(\theta)\,\partial_\lambda r_\lambda(\theta)\big|_0
 =g(L,J)\big|_{\nu_0}=g(L,-T)\big|_p=1 .
\]
In particular $a=1/A$ in GC-002. A common affine normalization at the vertex and terminal cut, up to a constant boost, gives the small-gradient hypothesis. If an angle-dependent boost $A$ is used, the relevant condition is on $d\log A$ and its angular derivatives, independent of the absolute scale. Constancy of the terminal lapse by itself does not guarantee this unless its normalization is tracked back to the vertex.

**A useful weaker route.** On a smooth compact annulus of $N$ choose a smooth parameterization by generators and any transverse coordinate $u$ with $L=-2g^{-1}du$ on $N$. In the convention $g_{uv}=-2\Omega^2$ this identity holds there when $L=\Omega^{-2}\partial_v$. A family of graphs with displacement $u=-\lambda/2+o_{C^k}(\lambda)$ on one transverse cut and outgoing null normal is sufficient for the variation formula, provided smooth propagation in the exterior from that cut to the last one is available. Indeed the variation starts with $g(L,J)=1$ on that cut, and the same argument applies. The next step must justify propagation through any lower-regularity sheet in the annulus.
