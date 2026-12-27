# SP-029. A first-order mixed null-shear inequality

**Status.** Nonlinear vacuum cone estimate. This replaces the radial derivative assumptions of SP-026 by the integrated optical norm. It constrains a particular route via large mass gain at a fixed-factor annulus. It gives no unconditional spacetime obstruction and no continuation theorem by itself.

Use the notation of SP-021 and SP-026. On $I=[a,b]$, $a>0$, fix the luminosity gauge $g=r^2 c$, $d\mu_c=d\mu_q$ for $q$ unit round, $c(a)=q$. Let $h=c'/2$, $\kappa=r|h|_c^2/2$, $T=\operatorname{tr}_{g}\underline\chi$, $W=\underline\chi-Tr^2c/2$, and $z$ the torsion defined there. We use the nonlinear identities
\[
 \begin{split}
 z'+2z/r&=-\operatorname{div}_c h +d\kappa,\\
 (r^2T)'&=-\kappa r^2 T+2(\operatorname{div}_c z+|z|_c^2-K_c),\\
 (W')^{\mathrm{tf}}&=(1/r-\kappa)W-Tr^2h/2
             +\mathcal D_c z+2(z\otimes z)^{\mathrm{tf}} ,
 \end{split}                                                     \tag{29.1}
\]
where $\mathcal D_c z=\nabla^c_i z_j+\nabla^c_j z_i-(\operatorname{div}_c z)c_{ij}$. These follow from the generator-normalized hierarchy in Cz §2. All statements are for smooth data. All bulk integrals use $dr\,d\mu_q$. All tensor norms can be taken with $q$ or $c$ up to constants. Put
\[
 \epsilon^2=\sup_x\int_I |h(r,x)|_c^2\,dr,\quad
 Z=\int |z|_c^2,\quad Z_a=\int_{\mathbb S^2}|z(a)|^2,\quad
 \mathcal T=\int_{\mathbb S^2}\sup_I |T(r,x)|,\quad
 \mathcal K=\int |K_c| .
\]
Then for $\epsilon\le \epsilon_0(a,b)$,
\[
 Z+\frac{|m_H(b)-m_H(a)|}{L}
 \le C_{a,b}\left\{Z_a+
  \epsilon\big(\|W\|_{L^2}+\|W(b)\|_{L^1_x}\big)
       +\epsilon^2(1+\mathcal T+\mathcal K)\right\}.              \tag{29.2}
\]
In (29.2) $L$ is the physical length unit. In particular the estimate uses the supremum in angle **after** radial integration. Neither $\|\partial_r h\|$, $\|\nabla h\|$ nor a pointwise bound on $h$ occurs. If $W(b)=0$, both initial torsion and $\epsilon$ vanish in a sequence, while $\mathcal T+\mathcal K=o(\epsilon^{-2})$, then an order-one mass increase forces $\|W\|_2\gtrsim\epsilon^{-1}$. The dependence on $W$ is achieved in order by a one-frequency differential rotation of SP-022 with fixed radial profile. At a terminal matching with bounded $W(b)$ the same lower bound holds.

## Mixed optical potential

Write $\nabla$ for the round connection, $C=\Gamma(c)-\Gamma(q)$, $H^j{}_i=c^{jk}h_{ki}$, and
\[
 \mathcal I f=r^{-2}\int_a^r s^2 f(s)\,ds,\qquad
 M=\mathcal I(H-\kappa\,\mathrm{Id}),\quad G=\mathcal I\kappa,\quad
 J=\int_a^r \kappa(s)\,ds.
\]
The determinant hypothesis gives $C^j_{ji}=0$, $\operatorname{tr} H=0$. Along each ray $\int_I |h|_c\le C\epsilon$, and integration of $c'=2h$ against fixed vectors implies
\[
 |c-q|_q+|M|_q\le C\epsilon,\qquad 0\le G,J\le C\epsilon^2 .
\]
The torsion equation, with a mixed index kept at equal radial times, is exactly
\[
 z_i=(a/r)^2 z_i(a)-\nabla_j M^j{}_i+
                    \mathcal I(C^k_{ji}H^j{}_k).                \tag{29.3}
\]
In particular no differentiation of an angularly dependent change of boost at an earlier radius is hidden in the error. The last term has bulk $L^2$ norm at most $C\epsilon\|\nabla c\|_2$ by Cauchy–Schwarz on each ray.

Set $F=(c-\tfrac12\operatorname{tr}_q c\,q)/2$ and
\[
 P=F-\frac2{r^2}\int_a^r s F(s)\,ds.
\]
Then
\[
 \|\nabla(M+G\mathrm{Id}-q^{-1}P)\|_2\le C\epsilon\|\nabla c\|_2. \tag{29.4}
\]
Indeed, for $f=c-q$,
\[
 \mathcal I H=\tfrac12 c^{-1}f-
 \tfrac12 \mathcal I\!\left(((c^{-1})'+2c^{-1}/r) f\right).
\]
To estimate an angular derivative of the difference from $\mathcal I(q^{-1}h)$ it is preferable to first differentiate $\mathcal I((c^{-1}-q^{-1})h)$. Its differentiated inverse term is bounded in $L^2$ by $C\epsilon\|\nabla c\|_2$ along the rays. In its remaining term integrate $\nabla h=\partial_r(\nabla c)/2$ by parts. The boundary and undifferentiated inverse difference terms cost $C\epsilon\|\nabla c\|_2$, the inverse derivative term costs $C\|\int_a^r|h||\nabla c|\,ds\|_2\le C\epsilon\|\nabla c\|_2$. Finally $d(\operatorname{tr}_q c)=(q^{-1}-c^{-1}):\nabla c$ by the volume condition, so the trace subtraction in $F$ has the same error. This proves (29.4). In particular
\[
 z=(a/r)^2 z(a)-\operatorname{div}_q P+dG+e,\qquad
 \|e\|_2\le C\epsilon\|\nabla c\|_2 .                            \tag{29.5}
\]

## Angular control from Gauss curvature

We prove
\[
 \|\nabla c\|_2^2+\|dG\|_2^2+\|dJ\|_2^2
 \le C\{Z+Z_a+\epsilon^2(1+\mathcal K)\}.                      \tag{29.6}
\]
The trace-free symmetric tensor $P$ satisfies on every unit sphere
$\int(|\nabla P|^2+2|P|^2)=2\int|\operatorname{div}P|^2$ by the integrated Ricci identity (equivalently the divergence Weitzenböck formula on trace-free two-tensors). Since $F=P+\int_a^r 2P(s)/s\,ds$ and $|d\operatorname{tr}_q c|\le C\epsilon|\nabla c|$, (29.5) gives
\[
 D:=\|\nabla c\|_2\le C(\sqrt Z+\sqrt{Z_a}+\|dG\|_2)
\]
after absorption. The Gauss curvature controls the gradient part of $\operatorname{div}P$. In detail,
\[
 K_c c_{ij}=q_{ij}+\nabla_k C^k_{ij}-C^k_{j\ell} C^\ell_{ik},\qquad
 q^{ij} C^k_{ij}=2c^{k\ell}(\operatorname{div}_q F)_\ell .
\]
Consequently
\[
 \operatorname{div}_q\operatorname{div}_q F
   =\tfrac12 K_c\operatorname{tr}_q c-1+E_0+\operatorname{div}_q E_1,\quad
 |E_0|\le C|\nabla c|^2,\quad |E_1|\le C\epsilon|\nabla c|.
\]
The same Volterra subtraction producing $P$ preserves the $L^1$ bound $C(1+\mathcal K+D^2)$ for the first three terms and the $L^2$ bound $C\epsilon D$ for the last vector field. Test (29.5) against $dG$, integrating by parts on each sphere. With $U=\|dG\|_2$ this yields
\[
 U^2\le C(\sqrt Z+\sqrt{Z_a}+\epsilon D)U
                 +C\epsilon^2(1+\mathcal K+D^2).
\]
Young's inequality and the bound for $D$ give (29.6), using $J=G+\int_a^r 2G(s)/s\,ds$. No lower bound on $K_c$ has been used.

## Testing the shear equations

Define $B^{jk}=M^j{}_i c^{ik}$ and decompose it as $B=A-G c^{-1}+B_{\rm sk}$, with $A$ symmetric trace-free and $B_{\rm sk}$ antisymmetric. Thus $A(a)=0$, $|A|\le C\epsilon$. The derivative bounds needed below are
\[
 |A'|\le C(|h|+\epsilon),\qquad
 \|\nabla^c B_{\rm sk}\|_2\le C\epsilon D.                       \tag{29.7}
\]
Indeed $M+G\mathrm{Id}=\mathcal I H$ has radial derivative $H-2\mathcal I H/r$ and $A$ is the symmetric part of $(\mathcal I H)c^{-1}$. The leading round expression $q^{-1}P q^{-1}$ is symmetric. Estimate (29.4), $|c^{-1}-q^{-1}|\le C\epsilon$, $\|\nabla P\|_2\le CD$, and the $C^0$ bound on $M$ give the second assertion, including the angular change of connection.

Multiply (29.3) by $e^J z^i$ with the index raised by $c$. In its divergence term replace $\nabla$ by $\nabla^c$, then integrate by parts on each sphere. The resulting errors are bounded by
\[
 C\sqrt{Z_a}\sqrt Z+C\epsilon(D+\|dJ\|_2)\sqrt Z .
\]
Here the angular derivative of the weight is estimated by (29.6). Integrate by parts once more for $B_{\rm sk}:\nabla^c z$ to put its derivative on $B_{\rm sk}$ or on the weight. By (29.7) this obeys the same bound. We obtain
\[
 \int e^J|z|_c^2=\int e^J
     \left(\tfrac12 A:\mathcal D_c z-G\operatorname{div}_c z\right)
   +\operatorname{Err},\quad
 |\operatorname{Err}|\le \tfrac14 Z+C Z_a+
                C\epsilon Z+C\epsilon^2(1+\mathcal K).          \tag{29.8}
\]
Here and below contravariant $A$ pairs directly with covariant tensors. In particular (29.1) gives the exact substitutions
\[
 \begin{split}
 \tfrac12 e^J A:\mathcal D_c z
 &=\tfrac12 A:(e^J W)'-e^J A:W/(2r)
       +e^J Tr^2 A:h/4-e^J A:(z\otimes z),\\
 -e^J G\operatorname{div}_c z
 &=-\tfrac12 G(e^J r^2T)' + e^J G(|z|^2-K_c).
 \end{split}                                                     \tag{29.9}
\]
Both non-affinity terms cancel with $J'=\kappa$. The derivative of $W$ may be used without trace projection because $A:c=0$. Integrate (29.9) in $r$ by parts in the two radial derivative terms. At $a$, both multipliers vanish. At $b$, their absolute boundary costs are bounded by $C\epsilon\|W(b)\|_1+C\epsilon^2\mathcal T$. The $A'$ and undifferentiated $W$ integrals are bounded by $C\epsilon\|W\|_2$ using (29.7) and $\|h\|_2\le C\epsilon$. For $G'$ and the contraction $A:h$ use
\[
 \sup_x \int_I (|G'|+|A|\,|h|)\,dr\le C\epsilon^2.
\]
These cost at most $C\epsilon^2\mathcal T$. Finally the last terms contribute at most $C\epsilon Z+C\epsilon^2\mathcal K$. Absorb into the left of (29.8), for which $e^J\ge1$. This proves (29.2) for $Z$. For the mass use SP-021 (3) with $\int|\kappa T|\le C\epsilon^2\mathcal T$.

If no control of $W(b)$ is given, insert a nonnegative radial cutoff vanishing at $b$ in (29.8)–(29.9). To avoid an unweighted error on the longer interval, use a nonincreasing cutoff $\chi$ equal to one on $[a,b']$, zero at $b$, $|\chi'|\le C/(b-b')$. Every preceding angular estimate with an $L^2$ norm remains valid with measure $\chi(r)dr$ because the Volterra integrals point only to smaller $r$ and $\chi$ is nonincreasing. The two extra terms with $\chi'$ cost at most $C_{a,b,b'}(\epsilon\|W\|_2+\epsilon^2\mathcal T)$. Thus the shorter-interval estimate holds without terminal shear control.

## Curvature variants and sharpness

Gauss gives $K_c=-r^2\rho-rT/2+\tfrac12 h:W$ in this normalization. Therefore $\mathcal K$ in (29.2) may be replaced by $\|\rho\|_1$, with $\mathcal T$ already present and $C\epsilon^3\|W\|_2$ absorbed into the shear term. The omitted magnetic curvature does not need to be estimated. This is a consequence of integrating the skew term by parts in (29.8). If one only has a magnetic curvature estimate, the alternative identity $\operatorname{curl}_c z=-r^2\sigma+\tfrac12 h\wedge W$ and $|B_{\rm sk}|\le C\epsilon^2$ control that same term.

For sharpness take zero starting torsion and one pulse of SP-022 with $h_0=A/N$, $a(\vartheta)=\chi(\vartheta)\cos N\vartheta$, $A\ne0$, and a fixed nonzero smooth radial profile. There $K_c=1$, $\epsilon\asymp1/N$, $T$ is uniformly bounded, $Z$ tends to a positive constant because the squared rapid sine has mean $1/2$, and $|\nabla^c z|\le C N$. The $W$ equation gives $\|W\|_\infty\le C(1+N)$ by direct integration for bounded initial $W$. The shorter-interval estimate, taking $b'$ after the pulse, forces $\|W\|_2\gtrsim N$. Thus the exponent of $\epsilon$ in front of $\|W\|_2$ in the shorter-interval result cannot be improved without additional assumptions.

If the terminal sphere has $T=W=z=0$ and $r=b$ in these units, then $m_H(b)/L=b/2$. On a round remote tail $Z_a=O(L^{-4})$. When the old input mass divided by $L$ is small and the annulus is fixed, the right side of (29.2) forces a definite lower bound for $\epsilon\|W\|_2+\epsilon^2(\mathcal T+\|\rho\|_1)$. Equivalently some bulk incoming or curvature estimate must degenerate. This conclusion concerns the selected luminosity gauge and does not exclude a different continuation mechanism.
