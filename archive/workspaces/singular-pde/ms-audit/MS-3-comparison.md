# MS-3a–d. Uniqueness of the small timelike filling

**Status.** Proposed comparison proof, to be checked separately. The fields from MS-2 are used on $u>0$ with the time orientation for evolution *from* a punctured spatial ball, possibly backwards in physical time. This is an interior uniqueness question, not an assertion of well-posedness for general weak data. The only high norm used on the difference is an angular derivative recovered by a two-sphere constraint.

## MS-3a. Hypotheses and the zero trace

Consider two classical vacuum metrics on the timelike side of the same characteristic front with its vertex omitted, each defined on all scales $0<V\le V_0$. On each fixed-factor annulus require the bounds of MS-2 in a common affine marking, with all lower-order bounds at size $\epsilon$ small, and on the regular timelike region closeness to the Cartesian model in scaled $C^3$ with curvature and one derivative $O(\epsilon)$. Only finitely many derivatives are needed. In particular use the following explicit near-front bounds for $s=u/v\in(0,1/5]$, $w=s$, at scale one:
\[
 |D^i W_0|\le C\epsilon w^{-7/6},\qquad
 \|w^{2/3}D^iW_0\|_{L^\infty_v L^2_u L^\infty_\theta}\le C\epsilon,\qquad
 |D^i(W_1,W_2)|\le C\epsilon w^{-1/6},\qquad
 |D^i(W_3,W_4)|\le C\epsilon
\]
through two conormal derivatives. Assume (9) pointwise at these orders, including $c/u,a/u$. For $W_0$ assume also $w^{2/3}D^i W_0$ square integrable over the shell, which follows from the displayed bound. The frame is parallel in $N=\partial_u$, aligned at $u=0$ as in (G1). Use the coordinate and connection fields of MS-2e–g; except for $n$ itself they are small deviations in the indicated norms. Suppose the following traces and their first angular derivatives agree at $u=0$:
\[
 E,b,c,a,\ h_i,h_L,\ P_{Xij},\ l_{ij},l_{Li},\
            \operatorname{tr} n,\ W_2-P,\ W_3,W_4 .              \tag{U1}
\]
No trace is required of $\widehat n,W_1,W_0$ individually. The scalar $P$ in the corrected trace is (2) of MS-2a. This is essential for comparison with a limit that could conceivably have a singular transverse derivative.

For solutions obtained by regularization with equal limits on the exterior side the matching in (U1) follows as follows. Every frame or connection variable in this list has $N$ derivative given by (G2) with the traced equation for $\operatorname{tr}n$. The worst right side is bounded by $C(1+w^{-1/3})$. For $N(W_2-P)$ use (1)–(3), so the nonintegrable $\Psi(p^4)$ is absent. For $N W_3,N W_4$ the two remaining second-row equations have sources involving only conormal derivatives of $W_1,\ldots,W_4$ and connection products. All these terms satisfy the same integrable power bound, including an angular derivative. Thus integration through $|s|\le\eta$ costs $C\eta^{2/3}$ at each fixed scale. Smooth approximations have no jump there. Passing to limits off zero, followed by $\eta\downarrow0$, proves (U1) if the respective exterior traces agree and the reference solution also satisfies this no-jump condition. For a given piecewise classical reference the latter condition must itself be checked, for example by the characteristic constraint identities in the tangential directions on the front. It cannot be inferred just from uniform convergence of the metric.

## MS-3b. Annular difference estimate

Compare in identical $u,v,\omega$ coordinates on the positive side. Write $\delta$ for the first minus second component map. Define $D_A$ by the square root of the integral in a full normalized shell of
\[
 w^{4/3}|\delta W_0|^2+|\delta W_1|^2
         +w^{-1/2}\sum_{h=2}^4|\delta W_h|^2.                    \tag{U2}
\]
Use the $M_0,S_0$ norms of MS-2f, denoted $M,S$ below. Let $G$ be the sum of $M$ norms of the differences of the regular entries of (9), the $M$ norm of $w^{1/6}\delta n$, the $S$ norms of $\partial_\theta\delta n,\partial_\theta\delta l$, the $M$ norms of $\partial_\theta\delta(\operatorname{tr} n),\partial_\theta\delta\widehat l$. Here $\partial_\theta$ means reference angular derivatives, and the $M$ norms on $C_L$ include the original factor $w^{-3/4}$. We claim
\[
                         G\le C D_A.                            \tag{U3}
\]
The constants do not depend on the shell. No time derivatives of difference fields are required.

To prove it, integrate the difference of the trace equations from zero. After subtracting the flat linear coefficient, every source is a product of a deviation and a difference. A deviation in $n$ or an angular derivative thereof is at worst $C\epsilon w^{-1/6}$. The products have $L^2_v L^1_u L^2_\omega$ norm bounded by $C\epsilon G$ even with the angular derivative on a difference, by Cauchy–Schwarz in $u$. Thus $\delta(\operatorname{tr}n)$ and its gradient have $M$ norm $\le C\epsilon G$. From (G2) for $h_i$ and $c_i$ with initial difference zero,
\[
 M(\delta h_i)+M(\delta(c_i/u))\le C(D_A+\epsilon G).
\]
Here the $h_i$ background is zero and the flat linear term in the $c$ equation is bounded. Division by $u$ averages the source with bounded integrating factor, using the extra $u$ in $c$ against $\delta n$. The same estimates for $\delta h_L,\delta(a/u)$ use (G3).

Apply (G4) to the incoming shear difference. Errors in the angular frame multiply an angular derivative of the deviation of $n$ (the isotropic background has zero angular derivative). Errors in the connection cancel on the identity. In the transverse term $c_i Nn$ use (G2). The error $\delta(c_i/u)\,u W_0$ costs $C\epsilon G$ in $S$ by the mixed norm hypothesis. Its background scalar trace term also costs $C(D_A+\epsilon G)$ by the already improved $\delta(c_i/u)$. The contribution $c_i\delta W_0$ costs $C\epsilon D_A$. The remaining products with the flat incoming size involve $\delta h_i$ or the trace gradient just bounded, and all other products have the extra small factor. The perturbed angular operator acting on the difference costs $C\epsilon G$, using the $\partial_\theta\delta n$ term in $G$. The round inverse of (G10) now gives
\[
 S(\delta n)+S(\partial_\theta\delta n)\le C(D_A+\epsilon G).
\]
Use the positive half-interval primitive of (G2) from a starting point averaged on $1/8<s<1/6$ to recover $M(w^{1/6}\delta n)$ with the same bound. This step avoids transporting an uncontrolled difference of incoming shear from the front.

Now (G2) gives the estimate for $E,b,P_{Xij},l$ and $l_{Li}$ by integration from zero, including the weighted estimate on $l_{Li}$ from the $W_3$ norm. The $N\widehat l$ equation (G3) has linear terms involving only $\delta\widehat l,\delta\widehat n$. After one angular derivative, all the remaining terms cost $C\epsilon G$ in the mixed integral norm above, so the zero starting difference gives $M(\partial_\theta\delta\widehat l)\le C(D_A+\epsilon G)$. Finally the gradient plus rotated gradient argument of (G13) controls the trace and twist derivatives with this bound. Absorbing $C\epsilon G$ yields (U3).

Subtract the two Bianchi systems, with principal operators of metric one, using $\delta(W_2-P)$ in the second slot of pair one alone. Divide terms according to the error ledger of MS-2d without any commutation. Then all the pair sources, beyond the reference flat coefficients on the genuine difference, have norms at most $C\epsilon D_A$ in $S$ (with weight $w^{2/3}$ for pair zero). In detail the principal differences are regular coefficient differences times conormal derivatives of solution two. For $W_0$ use the $L^\infty_v L^2_u L^\infty_\theta$ bound. The first-row exception costs the $w^{-3/4}$ bound on $\delta C_L$ against $W_0$, or the small pointwise $C_L$ weight against $\delta W_0$. The second-row correction costs $\partial_\theta\delta P$ and $u N\delta P$ in $S$, at most $C\epsilon D_A$ by (U3), (2)–(3) and the product rule, with the difference of the $m$ operator times $P$ of solution two also admissible. The other products have exactly the index counts of MS-2d. In particular $\|w^{-1/4}\delta P\|_S\le C\epsilon D_A$ because $1/2+2/6<1$.

The uncommuted current of MS-2d in metric one therefore gives the coercive negative bulk of (U2), with integrated error at most $C\epsilon D_A^2$. In applying the identity up to the front use $s\ge\eta$ first. The boundary flux tends to zero there. In fact $J_*\cdot du$ contains the corrected trace and $W_3,W_4$ differences, and $w^{4/3}|\delta W_1|^2$ tends to zero. The coefficient $a=O(w)$ on the $L$ contribution to $du$ requires some care: the rough pointwise bound alone gives only $w^{1+4/3}|\delta W_0|^2=O(1)$. Choose a common sequence $\eta\downarrow0$ on which its integrated contribution vanishes. Such a sequence exists by integrability of $w^{4/3}|\delta W_0|^2$. All other such terms vanish by the pointwise bounds, including the angular terms since $c=O(w)$. The additional $dv$ in $d(u-\eta v)$ obeys the same estimate. This limiting argument is on any fixed finite interval of positive scales.

