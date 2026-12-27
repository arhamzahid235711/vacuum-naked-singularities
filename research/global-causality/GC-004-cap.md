# GC-004. Past cap and the nearby wavefront at a smooth annulus

**Status.** Proposed proof, to be independently audited. The estimate addresses the formation of an embedded $C^2$ cut from a perturbed vertex. It does not assert that the entire cone has arbitrarily high angular regularity. Dependencies are standard local Cauchy theory for reduced Einstein equations, finite propagation, smooth Cauchy uniqueness, standard Sobolev product estimates, and a short-time wave estimate proved below up to the Euclidean free wave Strichartz estimate. The reduced-equation cutoff idea is due to Kehle–Unger, arXiv:2304.08455v1, §4, and the nonflat variant in Czimek, arXiv:2610.35836v1, Appendix B. Both passages were checked. The angular commutation and graph estimates below are additional arguments.

## Assertion and scope

Let $g_0$ be a smooth vacuum metric near a normal convex neighborhood of a point $p$ and a closed piece of its future light cone. Take a sufficiently small normal coordinate time $T>0$. The ball $r\le T$ at $t=T$ is in this neighborhood. Assume an exterior vacuum solution through a collar of the cut $t=r=T$ is $C^2$-matched to $g_0$ across this null cone there, in common coordinates, with one-sided $C^6$ regularity or better and common values of all derivatives through order two along the cone. This is a local hypothesis near the cut only. Use the old metric for $r\le t$.

For $d>0$ sufficiently small consider a reduced Cauchy extension at $t=T$ which agrees with the given glued data on $r<T+d$ and is made equal to $g_0$ for $r>T+2d$, as below. There is a constant $\kappa>0$ independent of $d$ such that this extension is vacuum in an open neighborhood of the following region:
\[
 0\le t\le T,\quad 0\le r\le t+\kappa d,\qquad
 -\kappa d\le t\le0,\quad 0\le r\le\kappa d.
\]
The extension agrees with $g_0$ for $0\le r\le t$ in the slab, and with the given exterior near the rim. Take $\lambda=\kappa d/8$. The future cone generated at the point $p_\lambda=(-\lambda,0)$ exists without caustics up to $t=T$ and its cut is the embedded graph
\[
  r=T+\lambda+o_{C^2(S^2)}(\lambda).
\]
The coordinates can use any orthonormal frame at $p$, with timelike axis equal to the unit vector defining the desired affine normalization.

## 1. Cauchy construction, support and powers of the width

Work in normal Cartesian coordinates $x=(t,x^1,x^2,x^3)$ centered at $p$, with $r=|x^{\rm sp}|$, $m=\operatorname{diag}(-1,1,1,1)$. Then $g_0=m+O(|x|^2)$ and
\[
 (g_0^{\alpha\beta}-m^{\alpha\beta})\,m_{\beta\gamma}x^\gamma=0
\]
by the Gauss lemma. Extend the coordinates smoothly to the exterior side in the assumed matching atlas. At the top cut write $y=r-t$. The one-sided difference of the metrics takes the form $h^*=y^3 H$ for $y>0$, with bounded derivatives of $H$ through order three. This follows by Taylor expansion in $y$ along the whole nearby cone. Write $H$ at zero for the leading coefficient.

Use generalized wave gauge with prescribed source $\Gamma^\mu(g_0)$, where $\Gamma^\mu(g)=g^{\alpha\beta}\Gamma^\mu_{\alpha\beta}(g)$. The gauge discrepancy of the old and new charts is $O(y^3)$ with the natural derivative estimates. To see this, write $n=dy$ and $B_\mu=n^\nu H_{\mu\nu}-\tfrac12 n_\mu\operatorname{tr}_{g_0}H$ at $y=0$. The coefficient of $y$ in $\operatorname{Ric}(g_0+h^*)-\operatorname{Ric}(g_0)$ is
\[
 3(n_\mu B_\nu+n_\nu B_\mu-g_0^{-1}(n,n)H_{\mu\nu}).
\]
Since the normal is null and the metrics are vacuum, $B=0$. This is exactly the vanishing of the quadratic term $3y^2 B^\sharp$ in the contracted Christoffel difference. At $t=T$, keep the metric and its spatial-spatial velocity, and solve the wave coordinate conditions for the four remaining velocities. This changes only the derivatives $\partial_t g_{0\mu}$ by $O(y^3)$. The relevant algebraic map is invertible since the initial surface is spacelike. For example at an orthonormal coordinate frame adapted to the slice it is diagonal with entries $-1/2,-1,-1,-1$ in the lowered discrepancy. Thus the physical metric and second fundamental form on the slice are unchanged.

Multiply the metric difference at $T$ by a smooth cutoff $\vartheta(y/d)$ equal to one for $y\le d$ and zero for $y\ge 2d$. Use the time derivative of the same product for the difference in spatial-spatial velocities. Keep the interior data unchanged. Solve the wave gauge equations at all points of the initial surface. In the cutoff layer this changes the preliminary time derivatives of the product by $O(d^3)$ with $j$-th space derivatives $O(d^{3-j})$, since the possibly larger differentiated-cutoff term is $d^{-1}y^3$ times the just-vanishing $B$ at the rim. At the uncut interface the same bounds hold with $d$ replaced by $y$. The data may fail the constraints in the cutoff layer, which will be outside the domain used.

Use $h=g_d-g_0$ for the reduced solution difference. Extend the fixed smooth background coefficients uniformly to a larger slab or work in the local domain of dependence, with all required points in the original coordinate patch. For example take $T$ so small that the ball of radius $10T$ and slab $|t|\le 2T$ lie there. Outside this patch extend the coefficients and the reduced *difference* equation smoothly with $h=0$ still a solution. The reduced equation is of the form
\[
 P_g h=g^{\alpha\beta}\partial_{\alpha\beta}h=F(t,x,h,\partial h),
 \qquad F(t,x,0,0)=0,
\]
where $F$ is smooth and at most quadratic in $\partial h$. Fix $\alpha=5/12$ (the same letter when used as a spacetime index has no relation to this exponent). For the slice norm $\mathcal E_s h=\|h\|_{H^s_x}+\|\partial_t h\|_{H^{s-1}_x}$ one has
\[
 \mathcal E_s h(T)\le C_s d^{7/2-s},\qquad 2\le s\le 3+\alpha .
\]
At integral orders this follows from support of volume $O(d)$ and the vanishing orders above. At the top fractional order the third spatial derivatives of the metric and second derivatives of velocities are piecewise bounded with Lipschitz constants $O(d^{-1})$ and possible jumps. The squared $L^2$ norm of their translation difference at shift $\ell$ is bounded by $C\min(d,|\ell|+|\ell|^2/d)$, by removing the crossing set of volume $O(|\ell|)$. Integrating this bound in the fractional difference norm gives $O(d^{1-2\alpha})$ since $\alpha<1/2$. Interpolate lower orders.

By local Cauchy theory about the fixed smooth solution there is a common slab with uniform $H^{3+\alpha}$ bounds. On this slab
\[
 \sup_t\mathcal E_s h(t)\le C_s d^{7/2-s}\quad(s=2,2+\alpha,3,3+\alpha).
 \tag{4.1}
\]
For clarity, divide the equation by its time-time coefficient. The usual differentiated energy for the linear operator with the indicated coefficients bounds $\mathcal E_s$ by its initial value plus the time integral of $C\mathcal E_s$ and $\|F\|_{H^{s-1}}$ on indexed subintervals. The coefficient bound uses $H^{3+\alpha}$ in space, one time derivative in $H^{2+\alpha}$, and the commutator estimate
\[
 \|[\langle D\rangle^{s-1},a]\partial_i z\|_2
 \le C\|a\|_{H^{3+\alpha}}\|z\|_{H^{s-1}},\qquad 2\le s\le3+\alpha.
\]
For the low coefficient frequencies this follows from the multiplier mean value bound and $|\xi|\widehat a\in L^1$. For coefficient frequency $N$ larger than or comparable to frequency $L$ of $z$, the bound for the pair of dyadic pieces is
$CN^{s-1-(3+\alpha)}L^{7/2-s}\|a\|_{H^{3+\alpha}}\|z\|_{H^{s-1}}$ by Fourier convolution and Cauchy–Schwarz, summable for $L\lesssim N$. The same proof works with a constant plus such an $a$. Product and composition bounds give $\|F\|_{H^{s-1}}\le C\mathcal E_s h$, using the uniform top order estimates. Gronwall proves (4.1). Pure time derivatives up to the integral part of $s$ with corresponding losses follow by differentiating the normal form of the equation.

The $C^0$ error is $O(d^{3/2})=o(d)$ by (4.1) with $s=2$. In the smooth background the future causal speeds obey $\dot r\le1+C|r-t|$ near $r=t\ge0$ when parametrized by $t$. Indeed on each radial line the supremum of the radial velocity is smooth in the metric and the radial direction, and equals one on the null cone by the Gauss lemma. In the perturbed metric add $O(d^{3/2})$. A uniform speed bound holds for the short negative interval. Comparison for $(r-t)_+$ and a sufficiently small fixed $\kappa$ put all future endpoints on the initial slice strictly inside $r<T+d$. The constraints and gauge therefore propagate there, and finite propagation for the difference equation with principal part $P_{g_0}$ gives equality on $r\le t$. In that comparison the extra potential is $\partial^2 g_d\in L^\infty_t L^3_x$ so the ordinary $H^1$ energy applies by $H^1\subset L^6$. Where the original exterior is smooth the solution at the rim is the same up to coordinate choice, by Cauchy uniqueness.
