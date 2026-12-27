# What the near-terminal geometry yields

## SP-009. Angular and incoming derivatives, and post-pulse shear

**Status.** Consequences of (12)–(20). The control of $Y$ after the pulse is stronger than the error $O_\epsilon(d)$ alone would imply. The order of limits is to take a sufficiently small fixed background, then $R$ arbitrarily small. Use the constant target $m(x)=4$ in (8), and reserve an open interval $I\Subset(1/2,1)$ where $c_1=1$ and all $\psi_i=0$.

First, on $0\le\tau\le T$, (20) holds also for a fixed finite number of $\tau$ derivatives, with two fewer angular orders per incoming derivative. Indeed $H_4,B_4,P_c,B_3,\bar A,\bar E,V$ have $\tau$ equations, so their first derivatives of the differences are $O_\epsilon(d^p)$ by the equations and one angular derivative. For the remaining variables commute $\partial_\tau$ into the $z$ equations, where the principal angular source for $H_3$ uses $B_3$, whose $\tau$ derivative was just estimated. Every other source is algebraic. Terms of highest incoming order of the unknowns in this second group are linear with bounded coefficients. Their initial errors are zero on $z=0$ by the given traces. Grönwall on $0\le z\le1$ bounds all the remaining first derivatives. Induction is identical, as each $\partial_\tau$ falling on $d$ returns $d$ and the derivative of $\mu$ returns $-2\kappa\mu$. The formal residual bounds include these derivatives by reserving a fixed additional number of orders in SP-005. This also justifies (21) with any fixed number of $t$ derivatives on a bounded interval, since $\partial_t=-\partial_\tau$ for fixed $R$.

We use the shorthand
\[
 \mathcal T_t\text{ as in (5)},\qquad
 \bar Y_0=\tfrac12(\mathcal L_B h_0)^{\rm tf},\qquad
 M_t(x)=4J_t(x),\qquad
 K_t^\sharp=\tfrac12\int_0^\infty e^{-s}
       \mathcal T_{-s}\big(M_{t+s}\bar Y_0\big)\,ds .
\]
Here $K_t^\sharp$ is a tensor, unrelated to Gaussian curvature. For $z\in I$, uniformly in bounded $0\le t\le L$ in fixed angular norms,
\[
 \frac{Y}{\mu_R}
    =e^{2\kappa t}Y_0+\mathcal T_t L_0+e^{-t}K_t^\sharp+o_{R\to0}(1).
 \tag{23}
\]
In this formula the first two terms can be individually large. The integral converges, and $K_t^\sharp=O_L(\|\bar Y_0\|_{C^k})$ in $C^k$ for fixed $k$. In fact the crude bounded-coefficient transport estimate $C e^{s/8}$ holds for $\mathcal T_{-s}$ as well, by smallness of $B$ in $C^{k+1}$. The analogous estimate for $J_{t+s}$ follows from the scalar transport generator $B\cdot\partial+D$.

To prove (23), write $Q^{[1]},Y^{[1]}$ for the coefficients of $d$ in (12). The Raychaudhuri equation gives, at $\tau=T-t$,
\[
 Q^{[1]}(z)=-\int_0^z
       \big((\mu Q_0)^2/2+|Y^{[0]}|^2+4V^{[0]}\mu Q_0\big)\,dz'.
\]
Thus $Q^{[1]}/a_R^2\to-M_t$ on $I$ for fixed $t$. Moreover it is bounded through the required angular orders by $C_\epsilon e^{t/4}$ throughout $[0,T]$. This follows from (13), the uniform bound on $V^{[0]}$, $\mu/a_R^2=d_R e^{2\kappa t}$ and the small rate (5). At $z\in I$ the inhomogeneity $G^{[1]}$ of the order-one shear equation, with operator (6) plus one, satisfies
\[
 G^{[1]}=-\tfrac12 Q^{[1]}\bar Y_0
                 +O_\epsilon(\mu+\mu_R e^{\sigma t}).
\]
Indeed every other term contains $q^{[0]}$, $Q^{[0]}$ or $Y^{[0]}$ (or an angular derivative of one), times bounded coefficients. The post-pulse identity $Y^{[0]}=\mu Y_0+\mu_R\mathcal T_t L_0$ is essential here. The zero initial data for $Y^{[1]}$ give
\[
 \frac{Y^{[1]}(T-t,z)}{a_R^2}
    =\int_0^{T-t}e^{-s}\mathcal T_{-s}
       \frac{G^{[1]}(T-t-s,z)}{a_R^2}\,ds .
\]
The integrand is dominated by $C_{\epsilon,L}e^{-5s/8}$ and converges to that defining $K_t^\sharp$. The estimates hold also after any fixed angular derivatives with the regularity reserved above. Since $d^2/\mu_R=O(R^\kappa)$ for bounded $t$ and $d a_R^2/\mu_R=e^{-t}$, (23) follows.

Write $\mathscr A$ for the generator of $\mathcal T_t$. By (6) and (12) on $H$,
\[
 (\mathscr A-2\kappa)Y_0=
 G_0=e^{2\ell_0}(\nabla\widehat\otimes E_0+E_0\widehat\otimes E_0)
       -\tfrac12 Q_0\bar Y_0 .
\]
Consequently
\[
 e^{2\kappa t}Y_0-\mathcal T_tY_0
       =-\int_0^t e^{2\kappa(t-s)}\mathcal T_s G_0\,ds .
\]
With $L_0=-Y_0+S_*$, for any chosen bounded trace-free $S_*$, (23) therefore gives
\[
 Y/\mu_R=\mathcal T_t S_*+O_L(\|G_0\|_{C^k}+\|\bar Y_0\|_{C^k})+o_{R\to0}(1).
 \tag{24}
\]
The two geometrical error norms tend to zero as the background tends to flat in the trace norms of SP-001. Taking $S_*=0$ is useful when seeking near-Schwarzschild data. Taking $S_*$ nonzero allows strict shear focusing along a marginal tube. One can also arrange the angular limit of $Y/\mu_R$ to vanish exactly at $t=0$ by taking $S_*=-K_0^\sharp$. The correction in (8) remains arbitrarily small in the stated initial norms.

## SP-010. A local marginally outer trapped tube

**Status.** Elliptic consequence of SP-008 and SP-009 under the same hypotheses. This gives a tube in the local strip, with no assertion of global outermostness or of any event horizon.

Fix $z\in I$. Transport angles along the incoming generators starting at $t=\log2$ and write a cut as $u=-R e^{f(\theta)}$. Use these coordinates in the following formula, evaluating the sphere coefficients first at a constant $t$ and then setting $t=f(\theta)$. The incoming normal is $N=\partial_u+b$, and the outgoing normal along a coordinate cut is $L=\Omega^{-2}\partial_v$. The graph's outgoing normal, paired to $-2$ with $N$, is
\[
 L_f=L+2\nabla_\gamma u+|\nabla_\gamma u|^2 N .
\]
The graph expansions satisfy
\[
\begin{aligned}
 \mathcal F(f):=\tfrac r2\theta_{L_f}
 &=\frac{Q}{2q}-\Delta_h f
   -2\langle E,\nabla_h f\rangle
   -\tfrac12(\bar Q+2+8\bar V)|\nabla_h f|^2
   -2\bar Y(\nabla_h f,\nabla_h f),\\
 \theta_N&=\bar Q/r .
\end{aligned}
 \tag{25}
\]
Here tensors in $h$ are converted to the coordinate frame. To check, write $U(\theta)=-R e^f$. The graph tangents are $X_A=\partial_A+U_A N$. The normal connection of $(N,L)$ is $E$ and $\nabla_N N=-4\Omega\underline\omega N$. Expand $-{\bf g}(L_f,\nabla_{X_A}X_B)$ and trace in $\gamma$. The terms are $\Omega^{-1}{\rm tr}\chi+2\Delta_\gamma U+4\langle E,\nabla_\gamma U\rangle-4\Omega\underline{\hat\chi}(\nabla_\gamma U,\nabla_\gamma U)-(\Omega{\rm tr}\underline\chi+8\Omega\underline\omega)|\nabla_\gamma U|^2$. Substitution gives (25), agreeing with the section formula in Zhou §14.

The interval $|t-\log2|\le 1/4$ is bounded away from either radial endpoint of the strip. The angular transport on this interval is close in $C^3$ to the identity, since its vector field in $t$ is $-W=-B+O_\epsilon(d)$. By SP-008 and the incoming derivative estimates in SP-009, the coefficients in (25) and their first two $t$ derivatives are close, in fixed $C^2$ norms, to those of
\[
 \mathcal F_{\rm Sch}(f)=1-2e^{-f}-\mathring\Delta f
 \tag{26}
\]
when the background is taken sufficiently small and then $R$ sufficiently small. Indeed $Q/(2q)=e^{-2\ell_0}(Q_0-e^{-(1+2\kappa)t}4J_t)/2+o_R(1)$, while $D,\bar V,\bar Y,E$ are small. This convergence does not require small $Y_0$. Composition with $t=f(\theta)$ shows the maps in (25) and (26) are close in $C^1$ as maps from a small ball in $C^{2,\alpha}(\mathbb S^2)$ to $C^{0,\alpha}(\mathbb S^2)$, for $0<\alpha<1$.

At $f=\log2$ equation (26) vanishes and has derivative $1-\mathring\Delta$, an isomorphism by the maximum principle and elliptic Schauder theory. The quantitative implicit function theorem, or contraction after applying this inverse, yields one solution in a fixed small ball for (25). Its distance from $\log2$ tends to zero with the coefficient errors. The incoming expansion is negative. The linearization is uniformly elliptic with strictly positive zeroth-order coefficient, so an outward variation in the $-N$ direction has a strictly positive supersolution. In particular this is strictly stable for this transverse null variation. Solutions for $z\in I$ fit together differentiably by the parameter-dependent implicit function theorem at each fixed $R$. The coefficient estimates are uniform in $z$ on $I$.

The tube is spacelike if $L_0=-Y_0+S_*$ with a fixed smooth trace-free section $S_*$ whose norm is bounded below at one point, after taking the background sufficiently small compared with this lower bound. In fact the dimensionless outgoing shear of a coordinate sphere in the normalized frame $(N,L)$ is $Y/q$. Equation (24) and $q/\mu_R=e^{2\kappa t+2\ell_0}+o_R(1)$ give a positive lower bound somewhere near the graph. The untraced calculation for (25) changes this normalized shear by at most $C(\|d_x f\|_{C^1}+\|d_x f\|_{C^0}^2)$ with bounded incoming coefficients. The outgoing shear of the marginal graph therefore does not vanish identically.

For detail on the causal signature, the normal part of the $z$ derivative of the tube is $b_*L_f-a_*N$ where $b_*>0$, because $dv(L_f)>0$, $dv(N)=0$ and $dv/dz=\delta$. The outgoing variation by $b_*L_f$ has first variation of $\theta_{L_f}$ equal to $-b_*|\hat\chi_{L_f}|^2$ by vacuum Raychaudhuri. This is obtained by following the orthogonal null generators by a parameter depending on the initial point. Terms from renormalizing the null normal vanish at $\theta_{L_f}=0$. The tangential component of the variation contributes zero. The inward-coordinate variation $-a_*N$ corresponds to variation $a_*/r$ of $f$. Thus
\[
 D\mathcal F(f)[a_*/r]=\tfrac r2 b_*|\hat\chi_{L_f}|^2 .
\]
The right side is nonnegative and nonzero somewhere. The strong maximum principle gives $a_*>0$ everywhere. The squared norm of the normal velocity is $4a_*b_*>0$. For $S_*=0$ the same argument gives only local achronal signature, allowing null portions. Neither the size of the tube in physical advanced time nor any late-time stability follows from this argument.

