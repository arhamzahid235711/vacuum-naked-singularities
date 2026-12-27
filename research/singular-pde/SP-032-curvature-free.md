# SP-032. Removing the initial Gauss-curvature budget in SP-031

**Status.** Quantitative nonlinear cone estimate and consequence of the slab theorem SP-031. All estimates are for smooth data, with constants independent of smooth higher norms. In particular neither the trace of the initial Gauss curvature nor that of any initial Weyl component occurs.

Use the cone notation of SP-029. Assume, for $p>2$,
\[
 \int_a^b \!\!
   \big(\|h,\kappa\|_{\infty}
        +\|\nabla^c h,d\kappa\|_{L^p_x(c)}\big)\,dr
 +\|W\|_{L^2_{r,x}}+\|T\|_{\infty}+\|z(a)\|_{L^p_x}\le M.       \tag{32.1}
\]
The cone is normalized by $c(a)=q$, $d\mu_c=d\mu_q$. Write
\[
 \epsilon^2=\sup_x\int_a^b |h|_c^2 dr,\qquad
 \nu=\epsilon+\|z(a)\|_{H^{-1}(q)} .
\]
Then, for $\nu\le1$,
\[
 \int_a^b\int |z|_c^2+
         |\mathfrak m(b)-\mathfrak m(a)|
     \le C_{a,b,p,M}\big(\nu^{1/2}+\nu^{1-2/p}\big).           \tag{32.2}
\]
In fact the bound on $\|z(a)\|_p$ in (32.1) may be relaxed using additional decompositions of the original torsion, but the displayed version is sufficient here. No such relaxation is used below.

The hypotheses (32.1) follow on the initial outgoing face of SP-031 with $v=r$ from that theorem's assumptions, (31.5), and the bound on $\|z(a)\|_p$. Indeed $h=X/r^2$, $\nabla^c\chi=\nabla^c X$ there since $\theta=2/r$, and $T$ is bounded by incoming Raychaudhuri. The $L^2$ norms of $W$ in the two notations are equivalent on the fixed annulus. Thus (32.2) closes the initial-cone part of that theorem with no $K_c$, $\rho$ or $W(b)$ hypothesis. An order-one radial gain of Hawking mass at small $\nu$ is impossible in a slab satisfying the stated coefficient bounds, irrespective of the incoming extreme curvature on the initial cone.

## Angular regularity of the coefficients

All Sobolev norms in the proof are in the fixed unit metric $q$. Constants depend only on the parameters in (32.2). As in SP-029 the bound $\|c-q\|_\infty\le C\epsilon$ and uniform equivalence to $q$ follow by integrating $c'=2h$. With $\nabla=\nabla^q$,
\[
 |\nabla h|\le C\big(|\nabla^c h|+|\nabla c|\,|h|\big).
\]
Gronwall in $r$ then gives $\|\nabla c\|_{L^\infty_rL^p_x}\le C$. Scalar or tensor coefficients bounded in $W^{1,p}(q)$ act by bounded multiplication on $H^s(q)$ for $-1\le s\le 1$. For $s=1$ use $W^{1,p}\hookrightarrow L^\infty$, $H^1\hookrightarrow L^{2p/(p-2)}$ and the product rule, then duality and interpolation. This applies in particular to $c^{\pm1}$ and $e^{\pm J}$ with $J(r)=\int_a^r\kappa$.

We have
\[
 \|h\|_{L^2_rL^\infty_x}\le C,\quad
 \int_a^b\big(\|h\|_2+\|\kappa\|_2\big)\,dr\le C\epsilon .
\]
The first follows from $|h|_c^2=2\kappa/r$. For the second use $\int\kappa\le C\epsilon^2$ over both variables and $\int\|\kappa\|_2\,dr\le(\int\|\kappa\|_1dr)^{1/2}(\int\|\kappa\|_\infty dr)^{1/2}$. The torsion equation in (29.1) and (32.1) now imply
\[
 \begin{split}
 \sup_r\|z\|_p+\int_a^b\|z'\|_p\,dr &\le C,\\
 \sup_r\|z\|_{H^{-1}}+\int_a^b\|z'\|_{H^{-1}}\,dr &\le C\nu .
 \end{split}                                                     \tag{32.3}
\]
For the second use $\|\operatorname{div}_c h\|_{H^{-1}}\le C\|h\|_2$, which follows from the just-proved coefficient bounds by integration by parts, and $\|d\kappa\|_{H^{-1}}\le C\|\kappa\|_2$. No radial derivative of $h$ is needed.

## Incoming trace at negative half order

Set $V=e^J W$. The trace of $W'$ is $2h:W$ by differentiation of $\operatorname{tr}_c W=0$, so
\[
 V'=e^J\big\{W/r-Tr^2h/2+\mathcal D_c z+
                   2(z\otimes z)^{\rm tf}+c(h:W)\big\}.           \tag{32.4}
\]
Here $h:W$ uses $c$. Consequently
\[
 \|V\|_{L^2_rL^2_x}\le C,\qquad
 V'=F_1+F_2,\quad
 \|F_1\|_{L^2_rH^{-1}_x}+\|F_2\|_{L^1_rL^2_x}\le C.
\]
Indeed take $F_2=e^J c(h:W)$, using the $L^2_rL^\infty_x$ bound on $h$. For $F_1$, the first-order angular operator $\mathcal D_c$ maps $L^2$ to $H^{-1}$ by the uniform coefficient bounds. Also $z\otimes z\in L^\infty_r L^{p/2}_x\subset L^\infty_r H^{-1}_x$ since $p>2$.

These estimates imply
\[
 \sup_{r\in[a,b]}\|V(r)\|_{H^{-1/2}}\le C.                       \tag{32.5}
\]
In detail subtract $\int_a^r F_2$ and call the remainder $V_0$. Then $V_0\in L^2_rL^2_x$ with $V_0'\in L^2_rH^{-1}_x$. Put $\Lambda=(1+\nabla^*\nabla)^{1/2}$ for the fixed tensor bundle. Differentiate $\langle V_0,\Lambda^{-1}V_0\rangle$, bounding the derivative by $2\|V_0'\|_{H^{-1}}\|V_0\|_2$. The integral in $r$ is bounded, and the quantity itself is bounded somewhere by its average. Add back the $L^\infty_rL^2_x$ primitive of $F_2$. This proves (32.5).

## Testing by a round inverse divergence

Let $\Pi$ be the fixed $L^2(q)$ projection onto the conformal Killing one-forms. Let $\Psi$ be the unique symmetric trace-free two-tensor on the unit round sphere with
\[
 -2\operatorname{div}_q\Psi=z-\Pi z .
\]
The divergence is injective on round trace-free two-tensors by the integrated Ricci identity, with image orthogonal to the conformal Killing kernel. Its inverse is bounded from $H^{-1}$ to $L^2$ and from $L^2$ to $H^1$ by first-order ellipticity. These assertions also follow by the adjoint argument in (31.6). This inverse and $\Pi$ are fixed in $r$. Thus by (32.3),
\[
 \sup_r\|\Psi\|_2+\int_a^b\|\Psi'\|_2 dr\le C\nu,\qquad
 \sup_r\|\Psi\|_{H^1}+\int_a^b\|\Psi'\|_{H^1} dr\le C .
\]
Interpolate and use Cauchy–Schwarz in $r$ for the differentiated term. With $p_*=2p/(p-2)$,
\[
 \sup_r\|\Psi\|_{H^{1/2}}+\int_a^b\|\Psi'\|_{H^{1/2}}dr\le C\nu^{1/2},
 \qquad
 \sup_r\|\Psi\|_{p_*}\le C\nu^{1-2/p}.                           \tag{32.6}
\]
For the latter use $H^{2/p}\hookrightarrow L^{p_*}$. The first inequality also holds with $e^{-J}\Psi$ in place of $\Psi$ since $\int\|\kappa\|_{W^{1,p}}\,dr\le C$.

Use the exact identity
\[
 \int_a^b\|z\|_2^2dr=\int_a^b\|\Pi z\|_2^2dr+
               \int_a^b\int \Psi:\mathcal D_q z .               \tag{32.7}
\]
All pairings in (32.7) and below use $q$. The first term is $O(\nu^2)$ by (32.3) and finite rank smoothness. Replacing $\mathcal D_q$ by $\mathcal D_c$ costs at most $C(\epsilon+\nu^{1-2/p})$. In fact the difference consists of $B_0\nabla z+B_1 z$ with $\|B_0\|_\infty\le C\epsilon$ and $\|\nabla B_0,B_1\|_{L^\infty_rL^p_x}\le C$. Integrate the derivative on $z$ onto $B_0\Psi$ and use (32.6) and (32.3).

Now use (32.4) for $\mathcal D_c z$. The integral of $\Psi:e^{-J}V'$ is $O(\nu^{1/2})$ by integration by parts in $r$, (32.5), and the weighted version of (32.6), including both boundary terms. The $W/r$, $Tr^2h/2$ and $c(h:W)$ terms are bounded in $L^1_r L^2_x$ and pair with $\sup_r\|\Psi\|_2\le C\nu$. The quadratic torsion term is bounded by $C\sup_r\|\Psi\|_{p_*}\sup_r\|z\|_p\sup_r\|z\|_2$. This proves the estimate for the first term of (32.2). The mass estimate follows directly from SP-021 (3), since $\int\kappa |T|\le C\epsilon^2$. This finishes the proof.

**Boundary of the result.** The extra hypotheses in (32.1) involving angular derivatives are integrated in the outgoing direction. They follow from (31.3) in the slab theorem, with the specified initial torsion bound, but do not follow from $\epsilon\to0$ in arbitrary cone data. In particular this proof does not rule out continuations in which the negative-angular-order Weyl estimate fails through a singular coefficient regime.

