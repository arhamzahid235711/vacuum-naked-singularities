# SP-035. A frequency-ordered truncation estimate at the mixed optical endpoint

**Status.** Nonlinear cone estimate. This strengthens SP-032 when $z$ and the angular boost gradient are controlled, removing all angular derivative assumptions on the outgoing shear and non-affinity. The proof accepts very narrow radial spikes and does not require control of the incoming shear at the terminal cut. It combines directly with the slab theorem SP-034.

## SP-035a. An angular Hilbert space estimate

Use a fixed compact angular manifold and a smooth metric bundle, $H=L^2$, $\Lambda=(1+\nabla^*\nabla)^{1/2}$ and the corresponding Sobolev norms. On a fixed radial interval $I=[a,b]$ let $V,\Phi$ be smooth with
\[
 \|V\|_{L^2_r H}\le M_0,\quad
 V'=F_1+F_2,\quad
 \|F_1\|_{L^\infty_r H^{-1}}+\|F_2\|_{L^1_r H}\le M_0,
\]
\[
 \|\Phi\|_{L^\infty_r H^1}\le M_0,\qquad
 \sup_r\|\Phi\|_H+\int_a^b\|\Phi'\|_H\,dr\le\nu\le1 .
\]
Then
\[
 \left|\int_a^b\langle V',\Phi\rangle\,dr\right|
                   \le C_{M_0}\nu^{2/3}.                       \tag{35.1}
\]
A version with $\|F_1\|_{L^2_rH^{-1}}$ in place of $L^\infty_r$ has the exponent $1/2$.

**Proof.** Use the spectral projections $\Pi_j$ of $\Lambda$ on $[2^j,2^{j+1})$, $j\ge0$. Denote $V_j=\Pi_j V$ and $S_j(V)=\sum_{k\le j}\|V_k\|_H^2$. Choose $0\le\chi\le1$, smooth, equal to one on $[0,1]$ and zero on $[4,\infty)$. For $B>0$ use the low-to-high truncation
\[
 (\mathcal C_B(V))_j=\chi(S_j(V)/B^2)\,V_j .
\]
It has norm at most $2B$ in $H$, since only the terms with $S_j\le 4B^2$ enter. Its derivative is the identity wherever $\|V\|_H\le B$. Moreover
\[
 \|D\mathcal C_B(V)Y\|_{H^{-s}}\le C\|Y\|_{H^{-s}}
                         \quad(0\le s\le1),                    \tag{35.2}
\]
uniformly in $V,B$. Indeed, in addition to the bounded diagonal part the derivative has components
\[
 \frac2{B^2}\chi'(S_j/B^2)\,V_j
                           \sum_{k\le j}\langle V_k,Y_k\rangle .
\]
On its support
\[
 2^{-sj}\left|\sum_{k\le j}\langle V_k,Y_k\rangle\right|
  \le\sqrt{S_j}\Big(\sum_{k\le j}2^{-2sk}\|Y_k\|_H^2\Big)^{1/2}
  \le C B\|Y\|_{H^{-s}}.
\]
Squaring and summing uses $\sum_{S_j\le4B^2}\|V_j\|_H^2\le4B^2$. The ordering of the partial sums is essential for this argument at negative order. These computations may all be done first with finitely many spectral bands, with bounds independent of the truncation order, then passed to the limit for the given smooth functions.

Integrate $(\mathcal C_B(V))'$ against $\Phi$ by parts, including the two endpoints, at cost $C B\nu$. The remaining derivative is $(1-D\mathcal C_B(V))(F_1+F_2)$ supported where $\|V\|_H>B$, a set of measure at most $M_0^2/B^2$. By (35.2) the $F_1$ contribution costs at most $C_{M_0}B^{-2}$ using the $H^1$ bound on $\Phi$, while $F_2$ costs $C_{M_0}\nu$ using the $H$ bound. Choose $B=\nu^{-1/3}$. If $F_1$ is only in $L^2_rH^{-1}$, its cost is $C_{M_0}B^{-1}$ and one chooses $B=\nu^{-1/2}$. The case $\nu=0$ is immediate. This proves the claim.

## SP-035b. Cone hypotheses and angular metric bound

Use the luminosity annulus $I$ of SP-029, with $c(a)=q$ and the same determinant condition. Let $p>2$ and assume
\[
 \int_a^b\|\kappa(r)\|_\infty\,dr+
 \|W\|_{L^2_{r,x}}+\|T\|_\infty+
 \sup_r(\|z(r)\|_{L^p_x}+\|dJ(r)\|_{L^p_x})\le M,
 \qquad J(r)=\int_a^r \kappa .                                  \tag{35.3}
\]
The norms refer to $q$ or the uniformly comparable $c$. In particular $\|h\|_{L^2_r L^\infty_x}\le C_M$ but that quantity is not required to tend to zero. In the double-null normalization along $u=0$, $J=\ell(r)-\ell(a)$ in the transported angular labels, so $\sup_r\|z,\eta\|_{L^p_x}\le C$ controls the last two terms. Let
\[
 \epsilon^2=\sup_x\int_I |h|_c^2\,dr,\qquad
 \nu=\epsilon+\|z(a)\|_{H^{-1}(q)}.
\]
For $\nu$ sufficiently small,
\[
 \int_I\int|z|_c^2+
 |\mathfrak m(b)-\mathfrak m(a)|
             \le C_{a,b,p,M}\big(\nu^{2/3}+\nu^{1-2/p}\big).   \tag{35.4}
\]
For $p\ge4$ the second power can be replaced by $\nu$, leaving $O(\nu^{2/3})$.

We first prove $\sup_r\|\nabla c(r)\|_p\le C$ with $\nabla=\nabla^q$. Use the mixed optical potential of (29.3)–(29.5), writing $P_0$ here for the $P$ of SP-029. Put $D(r)=\|\nabla c(r)\|_p$. The pointwise-in-radius version of (29.5) is
\[
 z=(a/r)^2z(a)-\operatorname{div}_q P_0+dG+e,\qquad
 \|e(r)\|_p\le C\epsilon D(r)+C\int_a^r
                     (\epsilon+\|h(s)\|_\infty)D(s)\,ds .        \tag{35.5}
\]
Indeed in (29.3) the connection error is bounded by $C\int_a^r\|h(s)\|_\infty D(s)ds$. For the potential error in (29.4), differentiate the product $(c^{-1}-q^{-1})h$ angularly first and integrate the $\nabla h$ term by parts in radius. Its upper boundary contributes $C\epsilon D(r)$, its other terms cost the displayed integral, and the angular trace difference has the same bound by $d\operatorname{tr}_q c=(q^{-1}-c^{-1}):\nabla c$. This proves (35.5). Also
\[
 G=J-\frac2{r^2}\int_a^r sJ(s)\,ds,
\]
so $\sup_r\|dG\|_p\le C$. Ellipticity and injectivity of the round trace-free divergence give $\|\nabla P_0\|_p\le C_p\|\operatorname{div}_q P_0\|_p$. This is the fixed smooth sphere $W^{1,p}$ elliptic estimate with the compact lower-order term removed using the trivial kernel. Since $P_0=F-2r^{-2}\int_a^r s F(s)ds$ and $F=c^{\mathrm{tf}(q)}/2$, the trace relation just used yields
\[
 D(r)\le C\|\nabla P_0(r)\|_p+C\epsilon D(r)+C\int_a^r D(s)ds .
\]
Absorb the small pointwise term and apply Gronwall using (35.3). This proves the angular metric bound without any $K_c$, $\nabla h$ or $d\kappa$ assumption.

## SP-035c. Applying the ordered truncation

The coefficient bounds just proved make $c^{\pm1},e^{\pm J}$ bounded multipliers on $H^{-1},L^2,H^1$, as in SP-032. The second line of (32.3) holds:
\[
 \sup_r\|z\|_{H^{-1}}+\int_a^b\|z'\|_{H^{-1}}\,dr\le C\nu .     \tag{35.6}
\]
In fact $\int\|h\|_2\,dr\le C\epsilon$ and
$\int\|\kappa\|_2\,dr\le(\int\|\kappa\|_1\,dr)^{1/2}
(\int\|\kappa\|_\infty\,dr)^{1/2}\le C\epsilon$. Estimate the torsion equation in $H^{-1}$ by integration by parts. There is no corresponding $L^p$ estimate on $z'$ claimed here.

As in SP-032 let $\Psi$ solve $-2\operatorname{div}_q\Psi=z-\Pi z$ in the trace-free round tensor space. Then
\[
 \sup_r\|\Psi\|_{H^1}\le C,\qquad
 \sup_r\|\Psi\|_2+\int_a^b\|\Psi'\|_2\,dr\le C\nu .
\]
Both bounds hold for $\Phi=e^{-J}\Psi$ as well, using (35.3). Put $V=e^JW$ and use (32.4). This time decompose its derivative as
\[
 \begin{split}
 F_1&=e^J(\mathcal D_c z+2(z\otimes z)^{\rm tf}),\\
 F_2&=e^J(W/r-Tr^2 h/2+c(h:W)).
 \end{split}
\]
The uniform $L^p$ bound on $z$ and the multiplier estimates give $\sup_r\|F_1\|_{H^{-1}}\le C$. The second term satisfies $\int\|F_2\|_2\,dr\le C$ by $h\in L^2_r L^\infty_x$ and $W\in L^2_{r,x}$. Thus (35.1) gives
\[
 \left|\int_a^b\int e^{-J}\Psi:V'\right|\le C\nu^{2/3}.          \tag{35.7}
\]
Use the fixed round pairing identity (32.7). The error of replacing $\mathcal D_q z$ by $\mathcal D_c z$ is $O(\epsilon+\nu^{1-2/p})$ by the estimates there, which require only the uniform $W^{1,p}$ bound on $c$, small $\|c-q\|_\infty$, and $\sup_r\|\Psi\|_{2p/(p-2)}\le C\nu^{1-2/p}$. The terms paired with $F_2$ cost $O(\nu)$, while the quadratic $z$ term costs $O(\nu^{1-2/p})$. If $p\ge4$, products of $z$ with $z$ and of $z$ with $\nabla c$ already lie in $L^2_x$, so both latter errors cost $O(\nu)$ by $\sup_r\|\Psi\|_2\le C\nu$. Equation (35.7) proves the torsion estimate in (35.4). The mass estimate follows by (3) of SP-021, since $\int\kappa |T|\le C\epsilon^2$.

## SP-035d. Combined observability criterion

Apply SP-034 on a fixed slab with uniform coefficient bounds and with $u=0$, $v=r$ the normalized luminosity annulus of a sequence of cones. Assume additionally only
\[
 \sup_{r\in[a,b]}\|z(0,r),\eta(0,r)\|_{L^p_x}\le C,
 \quad p>2,\quad c(0,a)=q,\quad
 \|z(0,a)\|_{H^{-1}_x}+\sup_x\Big(\int_a^b |h(0,r,x)|^2dr\Big)^{1/2}\to0 .
\]
Then $Z(0)+|\mathfrak m(b)-\mathfrak m(a)|\to0$. Indeed (33.3) controls $\int\|\kappa(0,r)\|_\infty dr$, (33.5) controls $\|W(0)\|_2$, and $T$ is bounded by Raychaudhuri as in SP-031. Therefore (35.3) holds. The conclusion does not require terminal incoming shear control, a separate bound for angular derivatives of the outgoing shear, or an initial Gauss or Weyl curvature budget.

In particular a macroscopic past-horizon construction with an order-one mass gain, small integrated outgoing shear and small initial torsion must evade at least one hypothesis. It may lose incoming optical width, have unbounded initial connection or lapse concentration, violate the angular coercivity condition, generate unbounded terminal dual curvature, or violate the scalar and expansion integrals of SP-034. This criterion does not exclude a different mechanism for complete future null infinity.
