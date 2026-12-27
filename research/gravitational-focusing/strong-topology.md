# Stronger free-data norms on the outgoing segment

## GF-006. Residual trapping and marginal cuts with fractional regularity in the generator parameter

**Status.** The density and continuity estimates below are independent proofs. Trapping and marginal cut conclusions use Z's robust rectangle estimates as inputs, as in GF-005. See the source map at the end of this note. Here Z is Yuwen Zhou, *Trapping the vacuum naked singularity* (2026).

**Hypotheses and topology.** Use the regular outgoing parameter $v\in[0,V]$ of Z and the integer orders of its genericity construction. Put $m=N_{\rm p}-1$, $m_v$ as in its outgoing-data space, and require
$\lfloor N_1/2\rfloor\ge N_{\rm p}+3$ with $N_1$ the shear-profile regularity order in Section 4 of Z. Equivalently it suffices to assume the following bounds on the background normalized free tensor $X_{\rm bg}$, trace-free relative to the fixed corner metric $\gamma_0$,
\[
 \|X_{\rm bg}(v)-X_0\|_{H^m_x}
 +\|v\partial_v X_{\rm bg}(v)\|_{H^m_x}\le C v^{c_T},\quad
 X_0=X_{\rm bg}(0),\quad c_T=\frac{\kappa}{10(1-2\kappa)},
 \tag{6.1}
\]
and the local $C^{m_v}$ regularity for $v>0$. Write $\lambda=\kappa/4$ and choose
\[
 0<\sigma<\min(c_T,\lambda/N_{\rm p},1/2),\qquad a=1/2+\sigma .
\]
On $X-X_0$ impose the Hilbert norm $H^a((-\infty,V];H^m(S^2))$ after zero extension for $v<0$, together with the $C^{m_v}$ seminorms on compact subintervals of $(0,V]$ times the sphere. Denote this affine space of trace-free fields by $\mathcal X_a$. It is Fréchet and embeds continuously in Z's space by the one-dimensional Sobolev embedding. Indeed the Hilbert part's zero-extension condition is a closed linear condition, it enforces the corner value by continuity, and local $C^{m_v}$ limits agree with the Hilbert limit in distributions. Thus simultaneous Cauchy sequences converge. The following conclusions hold.

1. $X_{\rm bg}\in\mathcal X_a$. The subset $\mathcal O$ where the characteristic area factor stays positive on **all** of $[0,V]\times S^2$ is open and contains the background when its area factor is positive.
2. Conditional on Z's robust open balls with fixed incoming data, lapse and corner, there is a residual subset of $\mathcal O$ with closed strictly trapped cuts and the families of outermost marginal cuts of GF-005 accumulating at the corner. The statement concerns an admissible space of data on the entire finite segment. It does not assert a residual property in a space of Cauchy data.
3. Arbitrarily close perturbations in this topology can also be chosen to agree in conformal class and lapse beyond a shrinking collar. The physical shear differences then tend to zero in $H^a_v H^m_x$ with zero extension to $v<0$. Consequently they tend to zero in $C^\alpha_v H^m_x$ for $0\le\alpha<\sigma$ and in the shear norms of Z. Exact matching of the transverse fields outside the collar is not claimed.

**Proof of the norm estimates.** For a Hilbert-valued function $F$ on $(0,V]$, locally absolutely continuous there, suppose
\[
 \|F(v)\|+\|v F'(v)\|\le C v^\delta,\qquad \delta>\sigma .
\]
Its zero extension has finite $H^a$ norm. If it is supported in $[0,2h]$ with $2h<V$, the norm is $O(h^{\delta-\sigma})$ for $h\le1$. To prove this, in the Gagliardo double integral group the pairs $0<w<v$ into $w<v/2$ and $w\ge v/2$. The first group costs at most a constant times $\int_0^{2h} v^{2\delta-2a}\,dv$ when $v\le 2h$. The second uses $\|F(v)-F(w)\|\lesssim v^{\delta-1}(v-w)$, giving the same bound. For $v>2h$ and $w\ge v/2$, use the same derivative bound up to $v=4h$, outside which the terms vanish. For $v>2h$ and $w<v/2$ integrate $v^{-1-2a}$ from $2w$ upward and use $\|F(w)\|\lesssim w^\delta$. Negative arguments cost a constant times $\int_0^{2h}\|F(v)\|^2v^{-2a}\,dv$. This proves the claim and (6.1) gives background membership.

For a smooth scalar cutoff $\chi_h(v)=\chi(v/h)$, equal to one on $[0,h]$, zero on $[2h,\infty)$, multiplication by $\chi_h$ tends strongly to zero on the zero-extended Hilbert space. For the Gagliardo seminorm split differences by the product rule. The term with $\chi_h$ times the difference of $F$ tends to zero by dominated convergence on positive arguments. In the other term, for positive $v$,
\[
 \int_0^V \frac{|\chi_h(w)-\chi_h(v)|^2}{|w-v|^{1+2a}}\,dw
 \lesssim
 \begin{cases}
 h^{-2a}&v\le4h,\\
 h v^{-1-2a}&v>4h .
 \end{cases}
\]
These bounds are dominated by $C v^{-2a}$ and tend to zero pointwise. Zero extension gives precisely the finite Hardy integral $\int\|F(v)\|^2v^{-2a}dv$. The interactions with negative arguments of $\chi_hF$ tend to zero by the same integral. No cutoff convention at negative arguments is needed.

For Z's pulse, put $h=v_0=\exp(-N_{\rm p}\nu\tau_a/\lambda)$ and $P_{\tau_a}=\psi X_{\rm p}$, using $c_0=1$. Its angular estimate is $\|P_{\tau_a}\|_{H^m}\le C e^{m\nu\tau_a}$. For $v\le 2h$ this yields
\[
 \|v^\lambda P_{\tau_a}\|_{H^m}\lesssim
 v^\lambda h^{-m\lambda/N_{\rm p}}\lesssim v^{\lambda/N_{\rm p}}.
\]
The same bound holds after $v\partial_v$ and after multiplying by $\chi_h$. Consequently the insertion
\[
 X_h=X+\chi_h\big(X_0+v^\lambda P_{\tau_a}-X\big)
\]
converges in $\mathcal X_a$ to every $X\in\mathcal X_a$. The local seminorms of the difference vanish eventually. This uses the parameter $\tau_a$ fixed for each pulse.

**Proof of openness and residuality.** The normalized free variable determines the determinant-fixed metric $c$ by
$\partial_v c=2T_c(X)$, $T_c(X)=\operatorname{sym}(X\gamma_0^{-1}c)$ and $c(0)=\gamma_0$. Equivalently, $c=\Psi\gamma_0\Psi^T$ with $\partial_v\Psi=X\gamma_0^{-1}\Psi$, $\Psi(0)=I$. The area factor $r$ solves
\[
 r''=-\tfrac18|\partial_v c|_c^2 r,\qquad
 r(0)=1,\quad r'(0)=\tfrac12\widetilde\Omega^2\Delta ,
 \tag{6.2}
\]
where $\widetilde\Omega$ is the fixed outgoing lapse and $\Delta$ the fixed corner value of $\Omega^{-1}\operatorname{tr}\chi$. Thus $\gamma=r^2c$ and $\widehat\chi=r^2\partial_v c/(2\widetilde\Omega)$. The ODEs in the algebra $H^m(S^2)$ give continuous dependence in $C^1_v H^m_x$ of $c,r$, and $c$ stays positive since $\Psi$ is invertible. Hence $\mathcal O$ is open. The physical shear depends continuously, in differences, in the zero-extended Hilbert norm. Indeed $c,r$ and their differences are bounded Lipschitz multipliers in $v$ with values in the $H^m$ algebra. Multiplication by such a function preserves $H^a_v H^m_x$ for $0<a<1$ by the difference formula. Differences of coefficients vanish at zero and tend to zero in $C^1_vH^m_x$, so their zero extensions belong to $H^a$ and tend to zero there even when multiplying the constant $X_0$.

Every robust ball of Z is open in $\mathcal X_a$, as its defining seminorm is continuous there. The insertion equals the exact pulse for $0\le v\le h$. Therefore, for every prescribed small scale threshold, the union of the robust balls at smaller scales is dense in $\mathcal X_a$, by the insertion proved above. Restricting this open dense union to $\mathcal O$ preserves relative density. Intersect countably many such unions with thresholds enforcing the final requirements in GF-005. Baire's theorem proves (2), with robustness at any fixed selected scale. This reasoning uses no continuity theorem for the spacetime solution map.

**Proof of conformal localization.** Inserting the tensor $X$ alone need not restore the conformal metric beyond $2h$. Instead solve the determinant-fixed metric equation for the pure pulse $X_0+v^\lambda P_{\tau_a}$ on $[0,2h]$, obtaining $c_p$. Let $c_b$ be the background. Interpolate the metrics and normalize the determinant,
\[
 Z_h=c_b+\chi_h(c_p-c_b),\qquad
 c_h=Z_h(\det_{\gamma_0}Z_h)^{-1/2}.
 \tag{6.3}
\]
For $0\le\chi_h\le1$ this is positive and matches $c_p$ for $v\le h$ and $c_b$ for $v\ge2h$. Both $c_p,c_b$ on this interval are uniformly bounded in $C^1_v H^m_x$, with bounded inverses. Set $\delta=\min(c_T,\lambda/N_{\rm p})$. Subtracting the two metric ODEs, then differentiating once on $v>0$, gives in $H^m_x$
\[
 \|\partial_v^i(c_p-c_b)\|\lesssim v^{1+\delta-i},\qquad i=0,1,2 .
\]
Indeed the initial difference of free fields is $O(v^\delta)$ with derivative $O(v^{\delta-1})$, and Grönwall gives the zeroth order estimate. The cutoff multiplies these bounds by uniform constants since every derivative of order $j$ on the transition costs $O(v^{-j})$ there. Smooth normalization in (6.3) preserves these difference bounds by the product rule, using $c_b''=O(1+v^{c_T-1})$. The map $T_c$ takes $\gamma_0$-trace-free symmetric tensors isomorphically to $c$-trace-free ones. Indeed in a $\gamma_0$-orthonormal basis diagonalizing $c$ its entries multiply by $(c_i+c_j)/2>0$. Thus $X_h^{\rm loc}=T_{c_h}^{-1}(\tfrac12 c_h')$ satisfies
\[
 \|X_h^{\rm loc}-X_{\rm bg}\|_{H^m}
 +v\|\partial_v(X_h^{\rm loc}-X_{\rm bg})\|_{H^m}\lesssim v^\delta
\]
on its support $[0,2h]$. The fractional estimate gives convergence with rate $O(h^{\delta-\sigma})$. The local mixed regularity follows by differentiating the metric ODE on compact positive intervals. Solve (6.2) for $r_h$, which stays positive by continuity. The same continuity proves (3). In particular the constraints are imposed on the interpolated metric, rather than linearly interpolating two already solved area factors.

**Sources checked.** Z, Section 4, the angular pulse lemma, hypothesis (X4) and the background estimates (X1)–(X5), and Section 16's seminorm, robust ball and final density construction. The parameter called $N_1$ above refers to the order printed in the definition of $K_{\mathfrak T}$ in Z. The topology here imposes positive fractional regularity beyond the critical exponent $1/2$ in the regular outgoing parameter. The exponent improvement depends on the background parameters and fixed angular order, and is small.

