# A single scale-dependent pulse and a conditional spacelike tube

This note studies a modification of the pulse in Yuwen Zhou's *Trapping the vacuum naked singularity* (2026), denoted by Z. The data and all implications from the explicit local estimates (W) below are proved here. The statement that characteristic developments obey (W) for these new data is a separate input. GF-012 describes which parts would have to be checked in the underlying PDE construction. In particular the main theorem of Z **does not state (W) for this pulse**. These results are local and do not settle completeness of future null infinity.

## GF-007. Choice of the pulse

**Status.** Proved from the stated angular assumptions and the characteristic ODEs. Use a compact sphere with corner metric $\gamma_0$, close to round, and a shift field $B$ with flow $\Phi_\tau$. Set
\[
 D=\operatorname{div}_{\gamma_0}B,\qquad
 I_t(x)=\int_0^t D(\Phi_y x)\,dy .
\]
The integral is oriented for either sign of $t$. Let $k=2\kappa$ be the exponent of the *squared* regular lapse on the incoming cone. Use the following definite choices,
\[
 0< k\le 1/20,\quad \lambda=k/8,\quad d=k/20,\qquad
 p=\frac{1+k-d}{1+2\lambda},\qquad c=p\lambda+d/2 .
 \tag{7.1}
\]
In particular $p+2c=1+k$, $0.68k<p-1\le0.70k$, and $0.15k\le c<0.16k$.

Assume a band $Z_0$ has an interior subband $Z_1$ invariant under $\Phi_{-\tau}$ for $\tau\ge0$. Assume $|D|\le k/30$ on $Z_0$ and, along trajectories staying in $Z_0$ for $0\le y\le T$,
\[
 |D_x^j\Phi_y(x)|\le C_j e^{j\nu y},
 \qquad 1\le j\le m_*,\qquad m_*\nu<\lambda .
 \tag{7.2}
\]
Use smooth data to the indicated finite orders, including $D\in C^{m_*}$. This is the small divergence and flow regime in Z, Sections 3–4, with $m_*=N_{\rm p}$. Let $\psi$ be a smooth, nonzero real function supported in the interior of $Z_1$, and $P$ a smooth symmetric $\gamma_0$-trace-free unit tensor on an open set containing $Z_1$. One can take an annular band and a local orthonormal frame on it. Fix $A_0=\sqrt{2}$. For $0<v<1$ use
\[
 T(v)=-p^{-1}\log v,\qquad
 Y(v,x)=A_0 v^\lambda
       e^{(I_{T(v)}(x)-dT(v))/2}\,
       \psi(\Phi_{T(v)}x)\,P(x).
 \tag{7.3}
\]
Extend by zero off $Z_1$ and at $v=0$. The free tensor near the corner is $X_0+Y(v)$ with $X_0$ the fixed corner value of $X$. Both the angular transport time and its weight depend on $v$.

For $j\le m_*$ one has
\[
 \|Y(v)\|_{C^j_x}+\|v\partial_vY(v)\|_{C^j_x}
 \le C_j v^{\lambda-j\nu/p}.
 \tag{7.4}
\]
On any fixed interval $-\!S\le \tau-T(v)\le S$ the support transported by $\Phi_\tau$ stays inside $Z_0$ if $\|B\|_{C^0}$ is sufficiently small relative to $S$ and the distance of $\operatorname{supp}\psi$ from the edge of $Z_0$. In fact this holds for all $0\le\tau\le T(v)+S$.

**Proof.** Every trajectory contributing to the support stays in $Z_1$ up to $T(v)$ by backward invariance. In particular the exponential is bounded by one on those trajectories. The derivative of order $j\ge1$ of $I_T$ is at most $C_j\int_0^T e^{j\nu y}dy\le C'_j e^{j\nu T}$ there, by the chain rule. Derivatives of the exponential satisfy the same bounds by the product rule. Taking $\partial_T$ adds the factor $(D\circ\Phi_T-d)/2$ or replaces $\psi$ by $B\psi$. These obey the same derivative bounds. This proves (7.4), including on the support boundary by continuity. The support statement after time $T$ follows by the finite-time bound on angular displacement.

Under (6.1) of GF-006, apply its metric interpolation (6.3) on $[h,2h]$ and its area equation (6.2) on $[0,V]$. This preserves $X=X_0+Y$ for $0<v\le h$ and restores the background conformal metric for $v\ge2h$. The proof there applies verbatim with
$\delta=\min(c_T,\lambda-m\nu/p)>0$ for $m\le m_*$ in the background regularity range. In particular the physical shear perturbation tends to zero in $H^{1/2+\sigma}_vH^m_x$ with extension by zero at negative $v$, for every $0<\sigma<\delta$, and the outgoing area factor stays positive. The taper parameter $h$ is independent of the evaluation scale $v\ll h$.

## The local geometric input (W)

Use double null coordinates $(u,v,\theta)$ as in GF-005, $r=-u$, $\tau=-\log r$, $N=\partial_u+b$, $L=\Omega^{-2}\partial_v$. Here $v$ is already the regular outgoing coordinate. Use $g$ for the angular metric, $\chi,\underline\chi$ for the second forms in the frame $(\Omega^{-1}\partial_v,\Omega^{-1}N)$, and set
\[
 S=\Omega\widehat\chi,\quad H=\Omega\operatorname{tr}\chi,\quad
 z=\Omega^{-2}H,\quad K_N=\Omega\underline\chi,\quad t=\operatorname{tr}_g K_N .
\]
As in GF-001 let $\eta_A=\frac12\langle D_A L,N\rangle$ and $D_NN=\lambda_N N$. A subscript $0$ on a field denotes its value frozen at $v=0$ in the same original angular labels. In particular
\[
 g_0=r^2\gamma_0,\quad r b_0=B,\quad
 \Omega_0^2=r^k\widetilde\Omega^2,\quad
 rz_0=\Delta,\quad r^{-1}K_{N,0}=-\gamma_0+\tfrac12\mathcal L_B\gamma_0,\quad rt_0=-2+D .
 \tag{W1}
\]
The frozen value of $\eta$ is a one-form $\eta_0$ independent of $r$, and $r\lambda_{N,0}=-k+2B\log\widetilde\Omega$. For the small-background assertion require
\[
 \|\gamma_0-\mathring\gamma\|_{C^2}+\|B\|_{C^2}
 +\|\log\widetilde\Omega\|_{C^2}+\|\Delta-2\|_{C^1}
 +\|\eta_0\|_{C^1}+k\le\epsilon,\qquad |D|\le1/4 \ \text{globally}.
 \tag{W2}
\]
All $C^j$ norms here use fixed smooth charts or a fixed reference connection. Constants in the following estimates may depend on the fixed background. Require a single vacuum development, $C^7$ for $v>0$, on
\[
 0<v\le h_0\le h,\qquad e^{-S_*}v^{1/p}\le r\le1
 \tag{W3}
\]
including the appropriate cone traces. The finite $S_*$ will be chosen using the fixed nonzero function $\psi$ alone, before making the background small. Assume the following scale bounds for some $0<\delta_0\le k/30$, $\xi=(v/r)r^{-\delta_0}$,
\[
 \begin{split}
 &\|r^{-2}(g-g_0)\|_{C^2}+\|r(b-b_0)\|_{C^2}
 +\|\log(\Omega/\Omega_0)\|_{C^1}
 +\|r^{-1}(K_N-K_{N,0})\|_{C^1}\\
 &\quad+\|r(\lambda_N-\lambda_{N,0})\|_{C^0}
 +\|\eta-\eta_0\|_{C^1}
 +\|r(H-H_0)\|_{C^0}\le C\xi,\\
 &\|r^{-1}S\|_{C^1}\le C r^{-\delta_0},\qquad
 \|r^{-1}S_0\|_{C^1}\le C r^k .
 \end{split}\tag{W4}
\]
For $(0,2)$ tensors the factors $r^{-1}$ here multiply the coordinate components. Equivalently $r^{-1}|S|_{\gamma_0}=r|S|_{g_0}$. Require the shear equation also for the frozen fields, $z\to z_0$ at fixed $r$ with the outgoing Raychaudhuri identity integrable up to zero, and incoming characteristic data
\[
 S(-1,v)=X_0+Y(v)+O(v),\quad S_0(-1)=X_0 .
 \tag{W5}
\]
The $O(v)$ is uniform in angle. It follows on the outgoing cone from $S=T_g(X)$ and $g(-1,v)=\gamma_0+O(v)$.

These bounds are required solely on a wedge narrower than $v\lesssim r^{1+k/20}$. Neither a lower bound on the focused expansion nor a priori trapped surfaces, a MOTS, or regularity estimates on derivatives transverse to the incoming cone beyond those explicitly written in (W) are assumed.

## GF-008. A shear comparison with an exact leading weight

**Status.** Proved from the local estimates (W) and the vacuum shear equation. Uniformly in the wedge, after decreasing $h_0$,
\[
 \left|
 r|S|_g-
 v^\lambda A_0 e^{-dT/2}
 e^{I_{T-\tau}(\theta)/2}\psi_{\rm abs}(\Phi_{T-\tau}\theta)
 \right|
 \le C\big(r^k+(v/r)r^{-2\delta_0}\big),
 \qquad \psi_{\rm abs}=|\psi|,\quad T=T(v).
 \tag{8.1}
\]
This avoids long-time comparison of perturbed and unperturbed flows.

**Proof.** The vacuum equation in this normalization is
\[
 \mathcal L S:=(\Omega\nabla_3) S+\tfrac12t S
   =\Omega^2(\nabla\widehat\otimes\eta+\eta\widehat\otimes\eta)
       -\tfrac12 H\,\widehat K_N .
\]
In components, $\Omega\nabla_3$ is $\partial_u+\mathcal L_b$ minus the action of $g^{-1}K_N$ on each covariant index. Use the **frozen** operator $\mathcal L_0$ on the difference $F=S-S_0$. In the scaled variables
\[
 G=r^{-2}g,\quad W=r b,\quad U=r^{-1}K_N,\quad C_4=r H,\quad F_4=r^{-1} S ,
\]
the left side of the shear equation is exactly
\[
 (\partial_\tau+\mathcal L_W)F_4-F_4
 -(G^{-1}U)\cdot F_4-F_4\cdot(G^{-1}U)
 +\tfrac12(\operatorname{tr}_G U)F_4 .
\]
The right side is $\Omega^2(\nabla^G\widehat\otimes\eta+\eta\widehat\otimes_G\eta)-C_4\widehat U/2$. These expressions are in fixed angular components. From (W4), $G$ is uniformly equivalent to $\gamma_0$ after shrinking $h_0$, since $\xi\lesssim r^{p-1-\delta_0}$ in the small-$r$ end and $\xi\to0$ uniformly as $h_0\to0$. Replacing every coefficient on the right by its frozen value costs $O(\xi)$. On the left, replacing only the operator by its frozen version costs $O(\xi r^{-\delta_0})$ using the single angular derivative of $F_4$. Thus
\[
 r^2|\mathcal L_0 F|_{g_0}\le C(v/r)r^{-2\delta_0}.
\]
Let $F_{\rm hom}$ solve $\mathcal L_0F_{\rm hom}=0$ with initial tensor $Y(v,\cdot)$ at $r=1$. The frozen projected derivative is metric compatible. Along an orbit $\theta(\tau)=\Phi_\tau x$ the norm $r|F_{\rm hom}|_{g_0}$ thus obeys the scalar homogeneous law with coefficient $-D/2$. For the difference $F-F_{\rm hom}$ the corresponding error is bounded by $Cv e^{(1+2\delta_0)\tau}$, with initial norm $O(v)$. The integral estimate is valid through zeros by using parallel transport in the tensor bundle. Since $|D|/2\le1/8$, integration yields
\[
 r|F-F_{\rm hom}|_{g_0}\le C v e^{(1+2\delta_0)\tau}.
\]
Changing the norm from $g_0$ to $g$ costs $O(\xi r^{-\delta_0})$ by (W4). The frozen part costs $O(r^k)$. Finally $r|F_{\rm hom}|_{g_0}=e^{-I_\tau(x)/2}|Y(v,x)|_{\gamma_0}$ and $I_T(x)-I_\tau(x)=I_{T-\tau}(\theta)$. These give (8.1).

## GF-009. Limiting expansion on the scale of a cut

**Status.** Proved from GF-008 and (W). Put $R=v^{1/p}$ and $r=R e^{-s}$. On $\{v=\mathrm{const}\}$ transport angles $x$ by $N$ starting at $s=0$ with $\theta=x$. Denote the resulting angle in the original coordinates by $\theta=\Psi_v(s,x)$. Then for any fixed $s\in[-S_*,S_*]$ the following convergence is uniform also in $s,x$,
\[
 \begin{split}
 q_v(s,x)&=\tfrac12 r z(-r,v,\Psi_v(s,x))\longrightarrow
 q_\infty(s,x)=\tfrac12\Delta(\Phi_s x)
 -\frac{e^{(1+k)s-I_s(x)}}{2\widetilde\Omega(\Phi_s x)^2}M(x),\\
 M(x)&=A_0^2 p\int_0^\infty
 e^{-(1+k)y+I_y(x)}\psi(\Phi_y x)^2\,dy .
 \end{split} \tag{9.1}
\]
In particular, as $\epsilon$ in (W2) decreases with fixed $\psi$,
\[
 \|q_\infty-(1-e^s\psi(x)^2)\|_{C^0([-S_*,S_*]\times S^2)}=o(1).
 \tag{9.2}
\]
The $v\to0$ limit is always taken for a fixed background. No uniformity in the constants of (W4) as $\epsilon\to0$ is needed. For a sufficiently large constant $S_{\rm out}$ fixed in terms of $\psi$ alone, and $S_*\ge S_{\rm out}$, every level $r\ge e^{S_{\rm out}}R$ is strictly outer untrapped for sufficiently small $v$.

**Proof.** On compact $s$ intervals, $\partial_s\Psi_v=r b(-r,v,\Psi_v)$ and (W4) imply $\Psi_v\to\Phi_s$ in $C^2_x$ and $\partial_s\Psi_v\to\partial_s\Phi_s$ in $C^1_x$ by finite-time ODE dependence. In the original angular labels Raychaudhuri reads
\[
 \tfrac12 r z=\tfrac12\Delta
 -\frac1{2r}\int_0^v\Omega^{-2}\big((rH)^2/2+(r|S|_g)^2\big)\,dv'.
 \tag{9.3}
\]
Let $\xi'=v'/v\in(0,1]$, $y=-p^{-1}\log\xi'$. Formula (8.1) at $v'$ gives
\[
 r|S|_g=A_0 R^c(\xi')^{c/p}
 e^{I_{y-s}(\theta)/2}|\psi(\Phi_{y-s}\theta)|+o(R^c).
 \tag{9.4}
\]
The errors are uniform in $\xi'$ because $k>c$ and $p-1-2\delta_0>c$. Also $rH=O(r^k+(v/r)r^{-\delta_0})=o(R^c)$ on this compact $s$ range. The displayed principal term divided by $R^c$ is uniformly bounded. In fact for $y-s\ge0$ and nonzero $\psi(\Phi_{y-s}\theta)$ the orbit stays in $Z_1$ up to $y-s$, so $I_{y-s}\le k(y-s)/30$. If $y-s<0$, its absolute length is bounded. Hence the normalized integral in (9.3) has a uniform integrable bound. Its factor is $vR^{2c}/r^{1+k}=e^{(1+k)s}$ by (7.1). For the leading term replace $\theta=\Psi_v(s,x)$ by $\Phi_s x$, using uniform convergence first for bounded $y$ and then the uniform tail estimate. The cocycle and change of variables give
\[
 I_{y-s}(\Phi_s x)=I_y(x)-I_s(x),\qquad
 (\xi')^{2c/p}\,d\xi'=-p e^{-(1+k)y}\,dy .
\]
This proves (9.1). The same tail argument with $|D|\le1/4$ and $\Phi_y\to\mathrm{Id}$ on compact $y$ intervals proves $M\to2\psi^2$ uniformly as $\epsilon\to0$, giving (9.2).

For the exterior sign one needs more than the compact-$s$ limit. Take $s\le0$, $R\le r\le1$ and repeat (9.3)–(9.4) with the **error bound** $C(r^k+v r^{-1-2\delta_0})$ in place of the little-oh term. Since $I_{y-s}\le k(y-s)/30$ wherever the profile is nonzero, the main contribution to the loss in (9.3) is bounded above by $C_\psi e^{(1+k-k/30)s}$ using a uniform bound for $\widetilde\Omega^{-1}$. The integral of the squared errors, including $rH$, is at most
\[
 C v r^{-1-k}(r^{2k}+v^2 r^{-2-4\delta_0})
 \le C\big(R^{p-1+k}+R^{3(p-1)-k-4\delta_0}\big)=o(1).
\]
Use $(a+b)^2\le2a^2+2b^2$ here. Taking $S_{\rm out}$ large first and then $v$ small gives the final assertion by the lower bound for $\Delta$.

## GF-010. A quantitative uniqueness and stability argument on a bounded logarithmic slab

**Status.** Proved from (W), GF-001–002, GF-009 and the vacuum cross-focusing identity. For all sufficiently small $\epsilon$ and then sufficiently small $v$, choose a fixed $S_*$ as below. Among cuts in the controlled slab $-S_*\le s\le S_*$ there is exactly one MOTS, and its outward stability eigenvalue is strictly positive. It is outermost on the controlled portion of the incoming cone. The assertion of uniqueness is confined to the bounded logarithmic slab. Every connected spacelike closed cut there is a graph as in GF-002.

**Cut equation and barriers.** Use $u=-R e^{-s(x)}$, evaluating the transported coefficients at $s=s(x)$ after taking any frozen angular derivatives. Write
$\gamma_v(s)=r^{-2}\Psi_v(s)^*g(-r,v)$ and use the same pullback convention for the other data. That is, $\Psi_v(s)^*$ only acts on the angular variables at a fixed $s$. From (W1)–(W4) and the convergence of the flow,
\[
 \begin{split}
 &\|\gamma_v(s)-\mathring\gamma\|_{C_x^1}
 +\|\partial_s\gamma_v(s)\|_{C_x^0}
 +\|r^{-1}K_N+\gamma_v\|_{C^0_x}
 +\|rt+2\|_{C^0_x}\\
 &\quad+\|r\lambda_N\|_{C^0_x}+\|\eta\|_{C^0_x}
 +\|q_v(s,\cdot)-(1-e^s\psi^2)\|_{C^0_x}
 \ \le \eta_* .
 \end{split}\tag{10.1}
\]
Here $\eta_*$ can be made as small as needed with $S_*$ fixed. In particular $\partial_s\gamma_v=2\gamma_v+2r^{-1}K_N$ in transported labels. These coefficients converge as $v\to0$ for fixed background, with $\gamma_v(s)\to\Phi_s^*\gamma_0$ in $C^1_x$. The analogous other limits are the pulled back frozen quantities and (9.1).

Define $\mathcal G_v(s)=r\theta_+(s)/2$. By GF-001 its exact expression is
\[
 \mathcal G_v(s)=q_v+\Delta_{\gamma_v}^{\rm frozen}s
 +(-1-rt/2+r\lambda_N)|ds|_{\gamma_v}^2
 -2r^{-1}\widehat K_N(\nabla_{\gamma_v}s,\nabla_{\gamma_v}s)
 +2\eta(\nabla_{\gamma_v}s).
 \tag{10.2}
\]
The limiting small-background model is $\Delta_\circ s+1-e^s\psi^2$. Choose a smooth nonnegative function $F$ supported in the open set where $|\psi|>0$ and with round mean $2$. Solve $\Delta_\circ H=F-2$ with zero mean. Choose $C_+$ so large that $e^{H+C_+}\psi^2\ge F$ everywhere. Then $H+C_+$ has model expansion at most $-1$. Choose a constant $-C_-$ below this graph, with $C_-\ge S_{\rm out}$ and $e^{-C_-}\max\psi^2<1/2$. This gives a positive model expansion at the outer cut. Fix $S_*>1+\max(C_-,\|H+C_+\|_\infty)$, also requiring the finite transport margin in GF-007 for this choice. Smallness in (10.1) now preserves both signs. The incoming expansion is negative by (W1)–(W4). Thus GF-002 gives an outermost MOTS between these graphs. All earlier radial levels are strictly outer untrapped by GF-009. A weakly outer trapped cut beyond this outer cutoff would have a minimum $u$ on a strictly outer untrapped level, contradicting (10.2) at that minimum.

**Uniform a priori estimate.** For any MOTS with $|s|\le S_*$, the frozen expression yields
\[
 |\Delta_\circ s|\le C+C\eta_*(|\nabla_\circ^2 s|+|ds|+|ds|^2).
\]
Constants depend on $S_*$ and $\psi$, not on derivatives in $s$ of the incoming coefficients. For $p_0=4$, integration by parts of $\operatorname{div}(|ds|^{2p_0-2}\nabla s)$ against $s$ and Hölder's inequality give
$\|ds\|_{2p_0}^2\le C_{p_0}\|s\|_\infty\|\nabla^2s\|_{p_0}$. The ordinary elliptic estimate on the fixed round sphere and absorption for sufficiently small $\eta_*$ give
\[
 \|s\|_{W^{2,4}}\le C_*,\qquad \|s\|_{C^1}\le C'_* .
 \tag{10.3}
\]
These bounds also hold for the linear interpolation between any two such solutions, with no assertion that the interpolation itself solves the equation.

**Variation on an arbitrary cut.** It is important here to linearize the *geometric* expansion. Differentiating just the frozen coefficients in (10.2) would call for unprovided derivatives. Let $g_f$ be the intrinsic cut metric and $f=-Re^{-s}$. Its torsion with the normal $N$ kept fixed is
\[
 \eta_f=\eta-K_N(\nabla_g f,\,\cdot\,)+\lambda_N df .
\]
This follows from $\eta_f(X_A)=-\frac12\langle L_f,D_{X_A}N\rangle$, with $X_A=\partial_A+f_A N$. In vacuum one has on *any* such cut
\[
 \tfrac12 D_f\theta_+[w]
 =\Delta_{g_f}w+2\eta_f(\nabla_{g_f}w)
  +\left(-K_{g_f}+\operatorname{div}_{g_f}\eta_f+|\eta_f|^2_{g_f}
        -\tfrac12(t+\lambda_N)\theta_+\right)w .
 \tag{10.4}
\]
For a direct verification use affine-label translates $u=f(x)+u'$ as new reference cuts, keeping $N=\partial_{u'}$ even if its nonaffinity is nonzero. GF-001 gives the two differential terms. For the constant variation, $D_NL_f=-\lambda_N L_f+2\eta_f^\sharp$ along the new normal family. Differentiating the trace of the outgoing second form gives
\[
 N\theta_+=-\lambda_N\theta_++2\operatorname{div}_{g_f}\eta_f
       +2|\eta_f|_{g_f}^2+2\rho-\chi_{L_f}\cdot K_N .
\]
Here the angular pairings are on the new sections, the derivative of the inverse metric contributes $-2\chi_{L_f}\cdot K_N$ and the transported tangent contributes $+\chi_{L_f}\cdot K_N$. The vacuum Gauss identity gives $2\rho-\chi_{L_f}\cdot K_N=-2K_{g_f}-t\theta_+$, proving (10.4).

Write $\Gamma(x)=\gamma_v(s(x),x)$ for the **evaluated** metric, $g_f=r^2\Gamma$, and put $Z=\eta_f-ds$. Varying $s$ by $w$ varies $f$ by $rw$. Conjugation by $r$ replaces $\eta_f$ by $\eta_f+d\log r=Z$. In dimension two, $r^2K_{g_f}=K_\Gamma+\Delta_\Gamma s$. Thus (10.4) gives the exact identity
\[
 \begin{split}
 \mathcal P_v[s]w:=-D_s\mathcal G_v(s)[w]
 =&-\Delta_\Gamma w-2Z(\nabla_\Gamma w)\\
 &+\left(K_\Gamma+\Delta_\Gamma s-\operatorname{div}_\Gamma Z-|Z|_\Gamma^2
         +(1+r(t+\lambda_N))\mathcal G_v(s)\right)w .
 \end{split}\tag{10.5}
\]
The term proportional to $\mathcal G_v$ is essential on the interpolation between solutions.

**Coercivity.** For any smooth $s$ satisfying (10.3) and $|s|\le S_*$, define $\mathcal L_s=-\Delta_\circ+e^s\psi^2$. We claim
\[
 \left|\int w(\mathcal P_v[s]-\mathcal L_s)w\,d\mu_\circ\right|
 \le C\eta_*\|w\|_{H^1}^2,\qquad
 \|\mathcal P_v[s]-\mathcal L_s\|_{W^{1,4}\to W^{-1,4}}\le C\eta_* .
 \tag{10.6}
\]
Indeed $\Gamma-\mathring\gamma$ is $O(\eta_*)$ in $C^1$ by (10.1), including $\partial_s\gamma_v\,ds$, and $Z=O(\eta_*)$ in $C^0$ since $df=r ds$ and $K_N=-r\gamma_v+O(r\eta_*)$. Equation (10.2) gives
\[
 \|\mathcal G_v(s)-(\Delta_\Gamma s+1-e^s\psi^2)\|_{L^\infty}\le C\eta_* .
\]
Only the Christoffel terms change on passing from the frozen to the evaluated Laplacian. Consequently $\mathcal G_v(s)$ is bounded in $L^4$, and
\[
 \Delta_\Gamma s+(1+r(t+\lambda_N))\mathcal G_v(s)
     =-1+e^s\psi^2+O_{L^4}(\eta_*).
\]
The potentially large second derivatives of $s$ thus cancel up to a small $L^4$ multiplier.

Finally $K_\Gamma-1$ is a divergence of an $O_{C^0}(\eta_*)$ vector plus an $O_{C^0}(\eta_*)$ scalar in the fixed round measure. To verify this subtract the Ricci tensors using the difference $C=\nabla^\Gamma-\nabla^\circ$ of their connections. The difference is a sum of round derivatives of $C$ and terms quadratic in $C$. Contract with $\Gamma^{-1}/2$ and pass the coefficient inside the round derivative. The coefficient and its first derivatives have the required bounds. The remaining difference in the contraction of the fixed Ricci tensor is $O(\eta_*)$. The same divergence estimate holds for $\operatorname{div}_\Gamma Z$. The difference of Laplacians has divergence principal term and first-order term with coefficients $O(\eta_*)$. Integration by parts, $H^1(S^2)\subset L^4(S^2)$, and Hölder prove the first estimate in (10.6). For the second test against $\varphi\in W^{1,4/3}$, using $W^{1,4}\subset L^\infty$, $W^{1,4/3}\subset L^2$, and the product rule on $w\varphi$. The same argument is valid by density for $W^{2,4}$ cut functions. In the geometric variation itself only classical cuts and their interpolations are needed.

The forms of $\mathcal L_s$ are uniformly coercive on $H^1$ since $e^s\psi^2\ge e^{-S_*}\psi^2$ and $\psi$ is not identically zero. This follows from compactness and the fact that a limiting zero-energy function is constant and vanishes where $\psi\ne0$. They also have a uniform inverse $W^{-1,4}\to W^{1,4}$. Indeed solve first by coercivity in $H^1$ using the embedding of the data into $H^{-1}$. Apply the fixed inverse of $1-\Delta_\circ$ to the equation with the bounded zeroth-order term moved to the right, using $H^1\subset L^4$. Therefore (10.6) gives uniform coercivity and uniform invertibility of $\mathcal P_v[s]$ in these spaces.

If two solutions exist in this slab, integrate $-D_s\mathcal G_v$ on their linear interpolation and pair with their difference in $d\mu_\circ$. The uniform coercivity gives equality of the solutions. At a solution, $\mathcal P_v[s]=(r/2)(-D_f\theta_+)r$. The incoming-cut operator $-D_f\theta_+$ has a positive principal eigenfunction $\phi$. Testing $\mathcal P_v[s]$ on $\phi/r$ gives a strictly positive principal eigenvalue for the unscaled operator, in fact at least $c_1 R^{-2}$ for some $c_1>0$. This finishes GF-010. The argument needs neither a sign for the Gaussian curvature of the deformed graph nor a bound on $\partial_s\widehat K_N$.

## GF-011. A connected spacelike tube, limiting area and normal speed

**Status.** Proved conditional on (W). For the pulse of GF-007 and sufficiently small background, the unique marginal cuts of GF-010, one on each sufficiently small incoming cone, form a connected spacelike tube of at least $C^1$ regularity for $v>0$. Their areas have an asymptotic
\[
 |\mathcal S_v|=C_{\rm area}\,v^{2/p}(1+o(1)),\qquad 0<C_{\rm area}<\infty .
 \tag{11.1}
\]
Their union is locally a one-way barrier as in GF-003. The smaller $v$ end converges to the corner in the $(u,v)$ coordinates. Every such cone also has a strictly trapped cut to the interior, already given by the upper barrier of GF-010.

**Proof of the area limit.** The solutions $s_v$ satisfy (10.3) uniformly. The coefficients in (10.2) converge in the norms needed for a map $W^{2,4}\to L^4$, uniformly for bounded cut functions with (10.3). Specifically the principal matrices converge uniformly, and so do the frozen Christoffel symbols and all the lower coefficients, on the closed logarithmic slab. Thus for $v,v'\downarrow0$ one has $\|\mathcal G_v(s_{v'})\|_{L^4}=o(1)$ since $\mathcal G_{v'}(s_{v'})=0$. Integrating the coercive derivative in (10.6) between $s_v$ and $s_{v'}$ shows $\|s_v-s_{v'}\|_{H^1}=o(1)$. By compactness in $C^1$ the limit is also unique there. Write it as $s_\infty$. The metric of the graph is exactly $R^2 e^{-2s_v}\gamma_v(s_v(x),x)$. Hence
\[
 C_{\rm area}=\int_{S^2}e^{-2s_\infty(x)}
     \frac{d\mu_{\Gamma_\infty}}{d\mu_\circ}\,d\mu_\circ,\qquad
 \Gamma_\infty(x)=(\Phi_s^*\gamma_0)(x)\big|_{s=s_\infty(x)} .
\]
This again means evaluation of a family of pulled-back metrics, without differentiating the graph in this expression. Uniform metric equivalence and bounded cut heights prove (11.1).

**Proof of the spacelike assertion.** At each positive $v$ the strict stability theorem GF-004 and the implicit function theorem give a local differentiable branch. The parameter-dependent coordinates are smooth for positive $v$ and the barriers have fixed room at the boundary of the logarithmic slab, so uniqueness identifies these branches on overlaps. The normal velocity per unit $v$ is $\Omega^2 L_f-b_{\rm n}N$. Here $\Omega^2=1/dv(L_f)$ and $b_{\rm n}$ denotes a scalar, distinct from the angular shift. Set $W_v=v b_{\rm n}/r$. Raychaudhuri and (10.5) at the MOTS give
\[
 \mathcal P_v[s_v] W_v
   =\tfrac12 r v\,\Omega^2|\widehat\chi_{L_f}|_{g_f}^2 .
 \tag{11.2}
\]
The contribution of the original outgoing shear to $\widehat\chi_{L_f}$ is $\Omega^{-2}S$, pulled back to the cut at frozen $u$. By the full second-form formula in GF-001, the remaining terms have pointwise norm at most
$C r^{-1}(1+|\nabla_\circ^2s_v|)$, using (10.1) and (10.3). Here trace-free projection is with the induced metric, identical to the frozen metric at the cut. Multiplying these remaining terms by $(rv\Omega^2)^{1/2}$ makes them $O(R^{(p+k-1)/2})$ in $L^4$ and hence negligible. On the other hand (9.4) with $\xi'=1$ yields
\[
 \tfrac12 r v\Omega^2|\Omega^{-2}S|_{g_f}^2
 =\frac{A_0^2}{2}\,
   \frac{e^{(1+k)s_v-I_{s_v}(x)}}{\widetilde\Omega(\Phi_{s_v}x)^2}
   \psi(x)^2+o_{C^0}(1).
\]
In particular the rescaled leading shear is uniformly bounded. The right side of (11.2) is therefore $e^{s_v}\psi^2$ plus a term arbitrarily small in $L^2$, by first choosing small background and then small $v$. This uses $A_0^2=2$ and the relation $p+2c=1+k$. Since $\mathcal L_{s_v}1=e^{s_v}\psi^2$, (10.6) and $L^2\subset W^{-1,4}$ imply
\[
 \|W_v-1\|_{W^{1,4}}\le o_{\epsilon\to0}(1)+o_{v\to0;\epsilon}(1).
\]
Consequently, for example, $\tfrac12 r/v\le b_{\rm n}\le \tfrac32 r/v$ everywhere. The squared norm of the normal velocity is $4\Omega^2 b_{\rm n}>0$, and the area derivative is $-\int b_{\rm n}t\,d\mu_{S_f}>0$. Applying GF-003 on compact subintervals of positive $v$ gives the causal comparison inside the controlled wedge, locally on each such subinterval.

**Limit of the conclusion.** Even a connected spacelike tube extending continuously to a singular corner in the coordinate sense cannot, by itself, establish a complete future null infinity. An exterior development and a completeness estimate in its physical normalization are additional requirements. The tube here has been constructed only from (W).

## GF-012. Transfer of the input bounds and the remaining PDE dependency

**Status.** The bounds for the input, the band transport, the rectangle covering, and the reduction to a data-uniform continuation statement are proved next. The data-uniform continuation statement is an external dependency. A proof of the full PDE scheme, or an independent verification of that scheme for these data, is not supplied here.

**Uniform first transport.** Let the orders, regularity of the corner fields, and angular flow bounds be those of Z, Sections 2–4, with $m_*=N_{\rm p}$, $\delta_0=\varsigma'$ and $e_*\le k/20$. Use $h_0<h/4$. For $0<V\le h_0$ set
\[
 R=V^{1/p},\quad r_b=e^{-S_*}R,\quad r_\sharp=r_b/2,\quad r_*=r_b/4,\quad
 V^\sharp=4V,\quad V_b=2V .
\]
Here $r_*$ denotes an endpoint radius, unrelated to a strip-width constant of Z. The rectangle $r_\sharp\le r\le1$, $0\le v\le V^\sharp$ lies inside $v\le\epsilon_1 r^{1+e_*}$ for all small $h_0$, with fixed $\epsilon_1>0$. Indeed $p-1>e_*$. For $v\le4V$,
\[
 -\log r_*-T(v)\le S_*+\log 4+p^{-1}\log4 .
\]
Thus the support of $Y(v)$ stays in the controlled band under the frozen flow through time $-\log r_*$ for every such $v$, by the last part of GF-007, after reserving this slightly larger finite-time transport margin. The $C^{N_{\rm p}}$ bound in (7.4) is uniform as $V\to0$.

In Z's first half-layer the sector satisfying the homogeneous transport from $Y(v)$ has initial value $P_0=Y(v)$ for each fixed $v$. The band transport lemma of Section 5 (label $\texttt{lem:band-transport}$) is stated for *any* symmetric tensor with this support condition. Taking $j,\ell\le N_{\rm ap}-1$ gives its bound $C r^{-1-j-\ell-\varsigma}$ for the transported quantity, in the frozen norm. Here the lemma is used with total order at most $2N_{\rm ap}-2$. The other initial contributions are the corner value $X_0$ with the frozen source, and
\[
 Q(v)=T_{\gamma_{\rm out}\to\gamma_0}
          T_{\gamma_0\to\gamma_{\rm out}}(X_0+Y(v))-(X_0+Y(v)).
\]
With $T_{A\to B}(X)=\operatorname{sym}(XA^{-1}B)$, its linear terms in $\gamma_{\rm out}-\gamma_0$ cancel. Therefore $\|Q(v)\|_{C^j}\le C v^2$ up to $j=N_{\rm ap}-1$, by (7.4) and the cone ODE. For clarity the estimate of this transported error uses the general commuted-transport comparison rather than a support requirement on $Q$. At order $j$ the homogeneous exponent is at most $1+j+1/4$ by the smallness of the background in Z's Step 7 (E8). Under the lower-order inductive bound $C v^2 r^{-3-i}$ for orders $i<j$, the commutator sources are at most $C v^2 r^{-4-j}$. Integration from $r=1$ gives $C_j v^2 r^{-3-j}$ at order $j$, beginning with the uncommuted estimate. Incoming derivatives follow by the transport equation. Since $v\le r$ here, the $Q$ contribution is bounded by $C r^{-1-j-\ell}$. This proves exactly the size bound used for the first half-layer. It does not use a separable expression $Y(v,x)=v^\lambda Y_0(x)$.

**Precise remaining input.** The following formulation isolates the continuation needed beyond this check.

*For each of these truncated rectangles, suppose the solution of the characteristic problem with the given corner and fixed incoming fields admits the bounds of the approximate-solution lemma and the pointwise corollary of Section 7 of Z, with constants uniform in the truncation, the traces of Section 14 and the regularity and compatibility on overlaps of Sections 11–13 and 19. Assume these statements in their data-uniform form for input fields satisfying the first half-layer estimate just proved, the cone regularity of the data lemma of Section 16, and continuous corner values. The regularity for $v>0$ is required on compact subrectangles, with no uniform bounds on pure $v$ derivatives as $v\to0$.*

Under this hypothesis the rectangle union gives (W). The pointwise corollary bounds scale-normalized errors between the development and the approximate solution by $C(v/r)^{N+3/4}r^{-\delta_0}$. The approximate-solution lemma, parts (1) and (3), bounds the deviations from incoming values by $C(v/r)r^{-2\varsigma}$ for the metric, shift, logarithmic lapse and all the nonsingular fields in (W4), and part (2) bounds $r|S|$ and its normalized first angular derivative by $C r^{-\varsigma}$. Since $2\varsigma\le\delta_0$, these yield (W4). One converts covariant derivatives to fixed components using metric comparison and the connection difference. For the metric itself, if $G=r^{-2}g$, $G_a=r^{-2}g_{\rm ap}$, and $E=G-G_a$, the bounds on $\nabla^G E$ give
$|\partial E|\le C\xi+C|E|\,|\partial G|$, so $|\partial G|$ is bounded by absorption since $\xi$ is small and $G_a$ has a bounded first derivative. The order-two estimate follows from $|\partial^2 E|\le C\xi+C|E|\,|\partial^2 G|$ by the same argument after bounding $\partial E$. The shift and remaining fields then follow by the ordinary connection formulas. The classical regularity for every $v>0$ follows by using Section 12's section corollary on arbitrarily chosen positive $v'$ with the data estimates away from zero. On overlaps of the rectangles use the same data and the stated uniqueness input, obtaining a single development. Every point of (W3) lies in a rectangle $r\ge r_b$, $v\le2V$ by taking $V=v$. The traces and the initial data give (W1), (W5). The smallness in (W2) is a restriction on the fixed background.

**Why an extension of the cited statement is required.** Z explicitly makes the frozen-pulse restriction in its theorem on approximate solutions and in its a priori theorem. The robustness radius of Section 16 itself contains a factor of order $r_*^{3/8}$. The difference between (7.3) and its prescribed frozen pulse cannot be put in that radius by the estimates here. The radius must not be invoked as if it already covered a time-dependent profile. The natural candidate for transferring the proof is the dependency argument of Z, Section 16, lemma with label $\texttt{lem:s16-uniform}$. In that argument the shrinking norm assumption is used for the first half-layer. GF-007 and the band estimate above provide an alternative for this step. The following are additional checks on the proposed transfer.

* The data are continuous at $v=0$ in $H^{N_{\rm p}-1}$ by (7.4) and have the joint regularity of the data lemma in Section 16. The cone equations of that lemma give the first derivatives, angular regularity and quantitative bounds for the determinant and the needed cone tensors, since the input remains in a bounded set of $H^{N_{\rm ap}+2}$ with $N_{\rm ap}+2\le N_{\rm p}-1$. Smoothness away from zero to the prescribed finite orders follows from the formula for $\Phi_T$ at finite time and the cone ODE.
* The corner value $X_0$ is unchanged. The decomposition into $v^\lambda\widehat P$ and $v^\lambda\widehat W$ in part (3) of the continuity proposition of Section 6 must be replaced by the two linear transports of $Y(v)$. For fixed $r\ge r_\sharp>0$ the $H^{n+4}$ norms of these transports tend to zero by (7.4) and finite-time bounds. No estimate uniform in $r_\sharp$ is inferred from this continuity argument. The uniformity lemma in Section 16 identifies parts (1) and (2) of that proposition as the ones used in the subsequent energy and continuation estimates.
* The base-step comparison, the outgoing-cone estimates (including the higher-step $O(v^i)$ errors), and the remaining higher-step estimates have to be applied for the new input. The initial-value estimates at $u=-1$ use the uniform angular cone bounds, while the exceptional zeroth iterate uses exactly the support calculation above. Section 8's discussion of truncation states that the estimates are on past sets, so it is natural to restrict to $v\le4V$ for each $V$. The trace argument uses $\|X-X_0\|_{L^2_x}=O(v^\lambda)$, which follows immediately from (7.3). None of these checks certifies the full proof of the original high-order vacuum estimates.

**Open points.** Even with (W) established, joining to the interior, extending the data to an asymptotically flat problem in a prescribed class, and demonstrating a complete future null infinity require independent arguments. No event horizon is inferred from the tube. No priority claim is made for this choice of pulse or these estimates.

