# SP-030. Curvature growth or loss of incoming optical width

**Status.** A quantitative necessary condition on a smooth vacuum continuation. The estimates below are exact nonlinear inequalities. No curvature smallness follows from the topology of the marked outgoing metric alone.

Consider a normalized outgoing luminosity annulus $a\le r\le b$ as in SP-029. Here use
\[
 \delta^2=\int_a^b \|h(r,\cdot)\|_{L^\infty_x(c)}^2\,dr .
\]
Keep $c(a)=q$ and write $\mathfrak m(r)=m_H(r)/L$. On a fixed-factor modification of a uniformly nondegenerate old round tail, this is controlled, up to constants, by $\int v\|\Delta S(v)\|_{L^\infty_x}^2\,dv$ if the angle-dependent change of variables from $v$ to $r$ preserves that mixed norm. A sufficient condition requiring no interchange of the mixed norms is $\sup_{v,x}v|\Delta S|\to0$, since the area and affine variables and their first derivatives are uniformly comparable on the annulus. An arbitrary angle-dependent reparametrization does not commute with taking the angular supremum. Under only small $\sup_x\int v|\Delta S|^2\,dv$, the original version SP-029 applies instead.

## SP-030a. Mixed angular integrability

For $\delta$ small the proof of SP-029 gives
\[
 \begin{split}
 Z+|\mathfrak m(b)-\mathfrak m(a)|
 \le C_{a,b}\big[ Z_a
  &+\delta\big(\|W\|_{L^2_rL^1_x}+\|W(b)\|_{L^1_x}\big)\\
  &+\delta^2(1+\sup_r\|T(r)\|_{L^1_x}+\|\rho\|_{L^1_{r,x}})\big].
 \end{split}                                                     \tag{30.1}
\]
Indeed in (29.9), $\|A'(r)\|_\infty\le C(\delta+\|h(r)\|_\infty)$, $\int_a^b\|G'\|_\infty dr\le C\delta^2$, and $\int_a^b\|A:h\|_\infty dr\le C\delta^2$. The estimate of $\int\kappa |T|$ uses the same ordering of the norms. Use Gauss to replace $K_c$ by $\rho$ or retain $K_c$ throughout. Formula (30.1) is also valid with $\|\rho\|_1$ replaced by $\|K_c\|_1$.

## SP-030b. From the cone to an incoming spacetime layer

Fix $\tau>0$. From each cut launch the future null normals $N$ paired to $-2$ against $\partial_r$, and affinely parametrize each generator by $s$, taking $s=0$ at the cut. Assume all these hypersurfaces are regular up to affine parameter $\tau$, with no focal point before it. The following estimates can be made generatorwise on the parameter domain even for immersions. Define $T(s)$, $Y(s)$ as the incoming null expansion and trace-free shape operator in a parallel-transported orthonormal screen frame. At $s=0$, $T(0)=T$, $|Y(0)|=r^{-2}|W|_c$. Write $A_-(s)$ for the incoming extreme curvature in this frame. Define
\[
 M=1+\tau^{-1}+\sup_{a\le r\le b}(\mathfrak m(r))_+,\qquad
 \mathcal A_p(\ell)=\|A_-\|_{L^p([a,b]\times\mathbb S^2\times[0,\ell],
                                    dr\,d\mu_q\,ds)} .
\]
Use of the initial angular labels in $\mathcal A_p$ is intentional. The Jacobi equation in the screen bundle gives the symmetric Riccati equation $S'=-S^2-A_-$ for $S=T\,\mathrm{Id}/2+Y$, and hence
\[
 \partial_s T=-\tfrac12 T^2-|Y|^2,\qquad
 \partial_s Y=-T Y-A_- .                                        \tag{30.2}
\]
The second identity uses the trace-free two-dimensional square identity. It does not require a spacetime estimate of a connection coefficient in any angular coordinate chart.

Raychaudhuri and absence of focal points imply $T(s)\ge -2/(\tau-s)$ for $s<\tau$. Otherwise integration of $T'\le-T^2/2$ forces blowup before $\tau$. At $s=0$, integration over the initial sphere using the Hawking mass gives
\[
 \sup_r\int_{\mathbb S^2}|T(0)|\le C_{a,b}M.
\]
Indeed $\int T(0)=16\pi(\mathfrak m(r)-r/2)/r^2$ and $T(0)^-\le 2/\tau$. Integrating (30.2) gives
\[
 \sup_r\int_{\mathbb S^2}\int_0^{\tau/2} (T^2+|Y|^2)\,ds
 \le C_{a,b}M .                                                 \tag{30.3}
\]
At fixed $r$, average the second equation in (30.2) integrated from $0$ to $s$ over $s\in[0,\ell]$, $0<\ell\le\tau/2$, then integrate in starting angle. By (30.3),
\[
 \int |W(0)|_c
 \le C_{a,b}\Big(\sqrt{M/\ell}+M+
           \int_{\mathbb S^2}\int_0^\ell |A_-|\,ds\Big).
\]
Cauchy–Schwarz in $s,x$ and then the $L^2_r$ norm give
\[
 \|W\|_{L^2_rL^1_x}
 \le C_{a,b}\big(\sqrt{M/\ell}+M+\sqrt{\ell}\,\mathcal A_2(\ell)\big).
                                                                    \tag{30.4}
\]
Combining (30.1) and (30.4) proves a simultaneous estimate for the outgoing shear, incoming shear, torsion, curvature and expansion. The bound deteriorates at precisely the angular-integrated incoming curvature scale measured here. For $p\ge2$, $\sqrt\ell\,\mathcal A_2$ may be replaced by $C_{a,b,p}\ell^{1-1/p}\mathcal A_p$.

For an embedded optical slab with coordinates $(r,x,s)$ obtained by these geodesics, $\mathcal A_p$ can be bounded by a constant times the physical spacetime $L^p$ norm on the same layer. In fact $\langle N,\partial_r\rangle=-2$ along every generator by geodesicity and commutation with the coordinate variation, and $\langle N,\partial_{x^i}\rangle=0$ by the same argument. Thus the spacetime density is $2r^2\exp(\int_0^s T)\,dr\,d\mu_q\,ds$, with $\exp(\int_0^s T)\ge(1-s/\tau)^2$ by the pointwise lower bound above. No upper bound on the Jacobian is needed for this comparison.

## SP-030c. The threshold

Suppose $M$ is bounded, $Z_a=o(1)$, $\delta\|W(b)\|_1=o(1)$, and the mass gain stays bounded below by a positive constant as $\delta\to0$. The same argument works with $Z$ bounded below in place of the mass gain. For a fixed sufficiently large $D$, independent of $\delta$, choose $\ell=D\delta^2\le\tau/2$. Equations (30.1) and (30.4), absorbing the term $C\sqrt{M/D}$ against that lower bound, give
\[
 \delta^2\big(\|\rho\|_{L^1_{r,x}}+\mathcal A_2(D\delta^2)\big)
 \ge c>0 .                                                     \tag{30.5}
\]
Either summand involving $\rho$ may be replaced by $\|K_c\|_1$ in this conclusion. If $K_c=1$, as in every differential-rotation pulse, or $\delta^2\|\rho\|_1\to0$, the incoming extreme Weyl curvature must satisfy
\[
 \mathcal A_2(D\delta^2)\gtrsim \delta^{-2},\qquad
 \mathcal A_p(D\delta^2)\gtrsim \delta^{-3+2/p}\quad(2\le p\le\infty).
\]
Over a layer of width proportional to $\delta^2$ the root-mean-square incoming curvature is therefore at least of order $\delta^{-3}$. This alternative applies also to the shorter-interval version of (30.1), with no terminal $W$ assumption, when the mass has already grown on a shorter annulus.

If the optical width itself varies, the proof gives the explicit condition
\[
 Z+|\Delta\mathfrak m|\le C\left[Z_a+\delta\|W(b)\|_1+
   \delta\big(\sqrt{M/\ell}+M+\sqrt\ell\,\mathcal A_2(\ell)\big)
      +\delta^2(M+\|\rho\|_1)\right]\quad(0<\ell\le\tau/2).
\]
In particular when $\sup_r(\mathfrak m(r))_+$ is bounded, $\delta^2\|\rho\|_1=o(1)$, the terminal and starting contributions vanish and $\mathcal A_2(\tau/2)=O(1)$, a fixed positive mass gain forces $\tau=O(\delta)$ if $\tau\le1$. This follows by choosing $\ell=\tau/2$.

**Scope.** The vacuum strip responsible for gluing to a past horizon need not admit an incoming foliation extending this far from every earlier cut. No statement is made here about geodesics beyond their optical caustics. The estimate quantifies why a proof relying on smooth incoming width and uniformly bounded curvature budgets cannot account for the high-frequency mass mechanism. Large ambient curvature or an alternative foliation is allowed by the original optical perturbation problem.

