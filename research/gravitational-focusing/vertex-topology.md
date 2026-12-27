# A stronger topology for the complete vertex cone

## GF-040. Statement and scope

This note supplements VC in the bridge manuscript. It assumes the matching and realization results there, including the finite-order endpoint construction and the local cap. Only the shape of the slope-changing layers is modified.

Write $t=\log v$, $F=vS=\frac12 c^{-1}\partial_t c$ in the fixed vertex marking, and let differences be between the perturbed and the given cone. In addition to the topology $\mathcal T$ of VC, one sequence can be made to satisfy
\[
 \|\Delta F\|_{L^1_t C^0_x}\longrightarrow 0,\quad
 \|\Delta F\|_{L^{2,q}_t C^0_x}\longrightarrow 0
          \quad(2<q\le\infty),\quad
 [\Delta c]_{C^{0,\alpha}_t C^0_x}\longrightarrow 0
          \quad(0<\alpha<1). \tag{40.1}
\]
The Lorentz norms here use the decreasing rearrangement of the scalar function $\|\Delta F(t,\cdot)\|_{C^0_x}$, with
\[
 \|f\|_{2,q}^q=\int_0^\infty(s^{1/2}f^*(s))^q\,\frac{ds}s,\qquad
 \|f\|_{2,\infty}=\sup_{s>0}s^{1/2}f^*(s).
\]
The time integral outside the angular supremum is part of the assertion. The conclusion is simultaneous for each fixed $q>2$, without uniform convergence as $q\downarrow2$. In fact one may replace the Hölder seminorms by the stronger seminorms
\[
 \sup_{t\ne t'}\frac{\|\Delta c(t)-\Delta c(t')\|_{C^0_x}}
 {|t-t'|(1+\log_+(1/|t-t'|))^\theta}\longrightarrow 0
 \qquad (\theta>0). \tag{40.2}
\]
Here $\log_+ y=\max(0,\log y)$. The separate unweighted bound $\|\Delta S\|_{L^\infty_v C^0_x}\to0$ remains necessary in the proof near the tip and is retained. These are convergence assertions on the conformal data. The affine area factor need not be close at infinity.

The underlying mechanism is a fixed slope loss produced by many groups at geometrically decreasing widths, with rapid oscillations within each group. The two choices serve different purposes. The first controls Lorentz norms, the second controls the modulus of continuity. Increasing the number of oscillations costs no extra integrated shear or energy.

## GF-041. Group profiles and estimates

Let $T_j(x)$ be the fixed smooth trace-free symmetric endomorphisms with $\sum_j\operatorname{tr}T_j^2=1$ from BR. Choose disjoint smooth compactly supported scalar bumps $d_j$ in $(0,1)$ with $\int_0^1(d'_j)^2=8$. Set
\[
 D(y,x)=\sum_j d_j(y)T_j(x)
\]
and extend by zero. At each $y$ the seed and its time derivative commute, and
$\int_0^1 \operatorname{tr}(D_y^2)\,dy/8=1$ pointwise on the sphere.

Fix finite $N,K\ge1$. Take disjoint open intervals $(y_i,y_i+w_i)$ in $(0,1)$ with $w_i=4^{-i}$, $1\le i\le N$. Define
\[
 D_{N,K}(y,x)=
  \sum_{i=1}^N \frac{\sqrt{w_i/N}}{K}
      \sum_{k=0}^{K-1}D\!\left(\frac{K(y-y_i)}{w_i}-k,x\right).
 \tag{41.1}
\]
This is smooth, compactly supported and still has $[D_{N,K},\partial_yD_{N,K}]=0$. Put $e_{N,K}=\tfrac18\operatorname{tr}((\partial_yD_{N,K})^2)$. Its integral over each group equals $1/N$, so
\[
 \int_0^1e_{N,K}(y,x)\,dy=1,\qquad
 \|e_{N,K}\|_{L^1_yH^m_x}\le C_m,\qquad
 \|\partial_y D_{N,K}\|_{L^1_yH^m_x}\le C_m/\sqrt N. \tag{41.2}
\]
The constants are independent of $N,K$. On the $i$th group the respective pointwise angular bounds of any fixed order for $D_{N,K},\partial_y D_{N,K}$ are $C_m\sqrt{w_i/N}/K$ and $C_m/\sqrt{Nw_i}$. These facts follow by differentiating the arguments and integrating over $K$ intervals of width $w_i/K$. The normalization $1/K$ of the amplitude is essential.

In a layer use
\[
 c=q_{\rm rd}\exp(\sqrt{\ell}\,h(x)D_{N,K}(y(t,x),x)),
 \tag{41.3}
\]
where $q_{\rm rd}$ denotes the chosen round metric in terminal labels, $h$ is bounded, and $0<\ell\le1$. Suppose $\partial_t y\le C/\ell$ and the union in $t$ over all angles of each group has length at most $C\ell w_i$. The coordinate is increasing in $t$. Then by commutation,
\[
 \|F(t,\cdot)\|_\infty
   \le \max_i \frac{C}{\sqrt{N\ell w_i}}\,\mathbf 1_{I_i}(t),
 \qquad |I_i|\le C\ell w_i . \tag{41.4}
\]
Here $I_i$ can be any covering interval of the asserted size. Overlap between different angle-enlarged intervals does not matter. At each fixed angle and time at most one summand is nonzero.

**Lorentz bound.** Put $A_i=C/\sqrt{N\ell w_i}$ and $m_i=\sum_{k\ge i} C\ell w_k$. Then $A_i$ increases, $m_i\le C'\ell w_i$ and $f^*(s)\le A_i$ for $s>m_{i+1}$, where $f=\|F\|_\infty$ in (41.4) and $m_{N+1}=0$. Therefore
\[
 \begin{aligned}
 \|F\|_{L^1_t C^0_x}&\le C\sqrt{\ell/N},\\
 \|F\|_{L^{2,q}_t C^0_x}^q
   &\le\sum_i(2/q)A_i^q m_i^{q/2}
       \le(2/q)C^q N^{1-q/2},\\
 \|F\|_{L^{2,\infty}_t C^0_x}&\le C/\sqrt N .
 \end{aligned} \tag{41.5}
\]
In contrast the $L^2$ norm is generally of order one. The estimates involve an envelope for the whole group, not the individual oscillations.

**Modulus bound.** For $f=c-q_{\rm rd}$, extended by zero, one has
\[
 \|f\|_\infty\le A=C\frac{\sqrt\ell}{K\sqrt N},\qquad
 \|\partial_t f\|_\infty\le B=C\frac{2^N}{\sqrt{N\ell}}.
 \tag{41.6}
\]
Thus the global $\alpha$ seminorm is at most $(2A)^{1-\alpha}B^\alpha$ by the bound $\min(2A,B|t-t'|)$. For $0<\theta\le1$, $s(1+\log_+(1/s))^\theta$ is nondecreasing. Splitting at $s=2A/B$ bounds the seminorm in (40.2) by
\[
 \frac{B}{(1+\log_+(B/(2A)))^\theta}. \tag{41.7}
\]
For fixed $\ell,N$ both bounds tend to zero as $K\to\infty$. Requiring (41.7) small with $\theta=1/n$ in stage $n$ suffices for every fixed $\theta>0$, and hence for every fixed $\alpha<1$ using also the uniform norm for separations at least one. This choice can entail extremely high but finite radial derivatives. The construction uses no uniform estimates for those derivatives.

A fixed change of generator labels from the terminal labels to the vertex directions only multiplies these estimates by bounded factors. Indeed $F$ transforms by conjugation under that map, and the determinant normalization of the pullback of $c$ uses a fixed positive factor independent of $t$. If these factors grow across an initial smoothing sequence, choose all subsequent tolerances smaller at each stage.

## GF-042. Preliminary layer

Take the preliminary interval $v\in[L,L+1]$, $\ell=L^{-1}$, $y=v-L$. Then $\partial_t y=v\sim L$, and (41.4) holds without any angular displacement of the intervals. In addition
\[
 \|S\|_{L^\infty_v C^0_x}\le C 2^N/\sqrt{NL}. \tag{42.1}
\]
One can choose $L$ after $N$ so this is as small as required. The later choice of $K$ leaves it unchanged.

The endpoint slope inversion in VC is uniform in $N,K$. Write $b=\phi/L$, $p=\phi'$ and let the initial expanding profile be $\phi=\alpha v+\beta$. On the unit $y$-interval the equations are
\[
 b_y=p/L,\qquad p_y=-h^2 e_{N,K} b,\qquad
 b(0)=\alpha+\beta/L,\quad p(0)=\alpha .
\]
Regard $h$ temporarily as a scalar parameter in a fixed bounded interval. By (41.2), the coefficients have uniform integral bounds in every fixed angular norm and in the parameter derivative norms. The integral equation, Gronwall and differentiation in $h,x$ give
\[
 b=\alpha+O(L^{-1}),\qquad
 p(1)=\alpha(1-h^2)+O(L^{-1})
\]
in those same fixed orders, uniformly in $N,K$. For example the first estimate follows by integrating $p/L$ once $p$ is uniformly bounded, and the second by inserting it against the unit-mass energy. Fix $0<\alpha_0<\min\alpha$. At $h_0=(1-\alpha_0/\alpha)^{1/2}$ the limiting derivative $-2\alpha h_0$ is uniformly nonzero. A pointwise implicit inversion on the compact sphere gives $h=h_{L,N,K}$ making $p(1)=\alpha_0$, with uniform fixed-order angular bounds. Positivity of $b$ follows directly for large $L$; $p$ is nonincreasing and ends positive.

The new affine profile is $\alpha_0v+\beta_L(x)$ with $\beta_L=\phi(L+1)-\alpha_0(L+1)$. Its angular size may be of order $L$. The next large radius must therefore be chosen after this layer has been fixed.


## GF-043. Main focusing layer and its inverse

Use $r=(\alpha_0v+\beta_L)/R$ as the continued affine parameter, with constant $\alpha_0$ from GF-042. In BR keep the original early controls and set
\[
 \delta=a^4,\quad \ell=\delta^2,\quad
 y=(r-r_*)/\delta^2,\quad r_*=1+a^2 c_0,\quad
 h=(1-a^2 c_1)^{1/2}
\]
in (41.3), with the constants $c_0,c_1$ of OP. Both $r_*$ and $h$ are independent of the angle. The early inverse only needs the intrinsic triple $(\phi,p,Z)$, with $p=\partial_r\phi$ and $Z=\phi^2\underline\eta$. All incoming fields may be arbitrary finite smooth fields at the later application of NE. There is no need for a uniform transverse-jet estimate as $K$ grows.

**Uniform endpoint estimates.** On the unit interval the system is
\[
 \begin{aligned}
 \phi_y&=\delta^2 p,\qquad
 p_y=-(1-a^2c_1)e_{N,K}\phi,\\
 Z_y&=-\tfrac12\operatorname{div}_c(\phi^2 c_y)
       +\delta^2(\phi\,dp-p\,d\phi).
 \end{aligned}
\]
The coefficient $\|c_y\|_{L^1_yH^m_x}\le C\delta/\sqrt N$ and uniform bounds on $c,c^{-1}$ in $H^m$ follow from (41.1)–(41.2), the algebra property and smooth composition. The first two equations are a linear system with uniform integral coefficient bounds. Writing $\phi_*,p_*,Z_*$ for the entrance data in a fixed bounded set, one obtains
\[
 \begin{aligned}
 \phi(1)&=\phi_*+O_{H^m}(\delta^2),\\
 p(1)&=p_*-(1-a^2c_1)\phi_*+O_{H^m}(\delta^2),\\
 Z(1)&=Z_*+O_{H^{m-1}}(\delta/\sqrt N+\delta^2).
 \end{aligned} \tag{43.1}
\]
The errors have the same bounds after one Fréchet derivative in the entrance variables. Indeed the first system is linear in these variables and the integral for $Z-Z_*$ is quadratic in the first two. Composing with the fixed early map preserves the estimates in a fixed small ball of early controls.

Consequently after dividing by $a^2$ the actual early residual differs from the zero-width jump residual by $O(a^2)$ in $C^1$ on this ball, uniformly in $N,K$. The jump residual uses $(\phi_*,p_*-(1-a^2c_1)\phi_*,Z_*)$. Its limiting derivative at zero is exactly the upper left isomorphism in BR. Choose a small ball on which the derivatives composed with that fixed inverse differ from the identity by less than $1/4$ for the limiting map. For small $a$, all $N,K$ and sufficiently small starting $z$ at this fixed $a$, the difference is less than $1/2$ and the value at zero is small enough for the usual contraction on the ball. This produces the intrinsic local inverse required by NE. Its local smoothness for fixed positive parameters is the ordinary implicit function theorem. Rotating the finite set of fixed angular coefficients gives smooth angular profiles as in BR. Any arbitrarily large finite radial derivatives and transverse jets cost only a smaller subsequent choice of the late boost and of the displaced-vertex parameter.

**Angular alignment.** At fixed $y$,
\[
 t=\log(R/\alpha_0)+\log(r_*+\delta^2 y-\beta_L(x)/R).
\]
Choose $R$ sufficiently large that
\[
 \|\beta_L\|_{C^0}/R\le \delta^2 w_N/10
\]
and $r$ on the support stays in a fixed positive range. Then the union over angles of the $i$th group is contained in a logarithmic interval of length at most $C\delta^2 w_i$, and $\partial_t y\le C/\delta^2$. Thus (41.4)–(41.7) hold. One need not align the individual $K$ repetitions for a $C^0$ angular norm. The remaining unweighted shear obeys
\[
 \|S\|_{L^\infty_v C^0_x}\le
 \frac{C\,\alpha_0 2^N}{R\delta\sqrt N}.
\]
The starting torsion of NE is $O(R^{-2})$ with a constant depending on the already fixed preliminary layer, so all these requirements can be met together.

The broad early profiles of OP occupy a bounded log interval and give $O(a)$ displacement, log derivative and every norm in (40.1)–(40.2) after the inverse is kept in its fixed ball. The affine starts and exits may be at large logarithmic times, but translations of the support do not affect these estimates. On the late profile $s=\lambda(r-r_{\rm exit})$ one has $\partial_t s=s+\lambda(r_{\rm exit}-\beta_L/R)$, uniformly bounded above and below on $1\le s\le2$ for small $\lambda$. The late log interval has bounded length. NE and TJ at fixed preceding construction give as small a late $C_s^1H^m_x$ profile as required by shrinking $\lambda$. Round gaps contribute zero.

## GF-044. Passage to the displaced cone

Fix all parameters through the bridge, terminal cut and cap. On any compact affine interval through a common Schwarzschild collar, the displaced data converge in $C_v^1C_x^0$ to the reference sheet as $\tau\downarrow0$. The tip estimate in VC applies after dividing the angular metric by $v^2$. For $v\le V$ the log derivative, $L^1_t$ and $L^\infty_t$ bounds for the difference of $F$ are thus at most fixed multiples of $V$ times the unweighted $C^1$ error. The infinite negative log interval causes no loss. For any scalar $f\in L^1\cap L^\infty$,
\[
 \|f\|_{L^{2,1}}\le C\sqrt{\|f\|_1\|f\|_\infty}
\]
by $f^*(s)\le\min(\|f\|_\infty,\|f\|_1/s)$. This handles every requested Lorentz norm as well. Uniform convergence and convergence of the log derivative imply all the modulus estimates.

On the escaping tail let $\varepsilon_\tau=\|B\|_{C^1}=o(1)$ with the impact parameter from VC. At fixed construction the terminal affine cut values $v_0(\vartheta)$ are uniformly bounded for small $\tau$, $E\asymp\tau$, and $w\ge1/2$. It follows that $\rho=r/r_h\ge c(1+\tau v)$ for $v\ge v_0(\vartheta)$ after decreasing $\tau$. The shear estimate in VC then gives
\[
 \sup_x|F(t,x)|
 \le C\varepsilon_\tau\frac{\tau v}{(1+\tau v)^2}.
\]
The right side has $L^\infty_t$ and $L^1_t$ norms $O(\varepsilon_\tau)$, since $dt=dv/v$. The fixed-reference tail has zero shear and a constant conformal representative. The angle map back to the vertex converges in $C^1$ to the fixed reference map, so the conformal difference is $o(1)$ in uniform norm. Its log derivative is bounded by $C\varepsilon_\tau$. For the comparison across a seam choose a fixed affine $V$ beyond all the starting values in a common Schwarzschild continuation of the reference. Split any difference quotient crossing it at $\log V$. The moduli are nondecreasing for $0<\theta\le1$, and the two bounds add. This proves (40.1)–(40.2) for the displacement step.

**Initial approximation.** On a fixed compact interval the original smoothing argument converges in all these norms by the same $V$ estimate. A fixed constant terminal representative has zero shear, so only its uniform approximation enters. The extension to the intrinsic class in GF-R3.7 also applies. On $v\ge L$ the original $F$ is $O(1/v)$, hence the discarded portion is $O(L^{-1})$ in both $L^\infty_t$ and $L^1_t$; the logarithmic cutoff has the same bounds and a small conformal difference. This proves all the strengthened convergence assertions for the smoothing and truncation step.

**Order of choices.** At stage $n$, fix the compact approximation and account for its angular distortion, then choose $a$ small for the broad control and the uniform intrinsic inverse. Choose $N$ large for the Lorentz estimates at $q_n=2+1/n$ and the weak endpoint, and for the integral estimates. Take $L$ sufficiently large for the preliminary slope inversion and (42.1). Choose the two finite repetition counts $K$ as large as necessary for (41.7) with $\theta=1/n$. Solve the preliminary adjustment. Then take $R$ large enough for the tail separation, angular alignment, small starting torsion and unweighted main-pulse shear. Finally decrease $\lambda$ for late matching and $\tau$ for the cap and end comparison. The bound $N^{1/q-1/2}$ handles every fixed $q>2$ for large $n$. Equivalently use the interpolation inequality between $L^{2,q_n}$ and $L^{2,\infty}$, directly on $s^{1/2}f^*(s)$. No parameter choice earlier in the list needs to dominate the radial derivatives of a subsequent layer.

## GF-045. A sharp limitation of this construction

Suppose the original complete vertex data have $F\in L^2_t C^0_x$ and strictly positive limiting slope. If $\|\Delta F\|_{L^2_t C^0_x}\to0$ for complete perturbed data, their limiting slopes converge uniformly to the original one. This rules out $q=2$ for the sequence whose outgoing slope collapses to zero.

**Proof.** Put $b=\phi/v$, $p=\phi'$ in the fixed vertex volume form. Then
\[
 \partial_t b=p-b,\qquad
 \partial_t p=-\tfrac12 b\,\operatorname{tr}(F^2),\qquad
 b(-\infty)=p(-\infty)=1.
\]
By concavity and positivity on the full ray, $0\le p\le b\le1$. The stable integral formula for the first equation gives $\sup_{s\le t}|\Delta b(s)|\le\sup_{s\le t}|\Delta p(s)|$. Integrate the second equation and apply Gronwall to obtain
\[
 \|\Delta b\|_\infty+\|\Delta p\|_\infty
   \le C\exp(C\|F\|_2^2)
     (\|F\|_2+\|\widetilde F\|_2)\|\Delta F\|_2,
\]
with $F,\widetilde F$ the initial and perturbed mixed fields, and the norms taken in $L^2_t C^0_x$. This uses $|\operatorname{tr}(F^2-\widetilde F^2)|\le C(|F|+|\widetilde F|)|F-\widetilde F|$ even for matrices not self-adjoint in the fixed reference. The limiting slopes equal the limits of $b$ by concavity. On the VC sequence the terminal conformal angular map converges to a fixed positive metric at each fixed construction while $r/v\to E=O(\tau)$. Thus the limiting vertex slope can be made uniformly as small as desired at each stage by the final choice of $\tau$.

Likewise, small log-Lipschitz *seminorm with denominator $|t-t'|$* for $\Delta c$, meaning ordinary Lipschitz control in the variable $t$, would imply $\|\Delta F\|_\infty\to0$ when $c^{-1}$ and $F$ of the original data are bounded. Together with the requested $L^1_t$ convergence it would force the forbidden $L^2_t$ convergence. This is why the moduli in (40.2) keep a nonzero logarithmic power.

This obstruction concerns collapse of the asymptotic slope. It does not show that an entirely different nonlinear mechanism cannot yield complete null infinity at small $L^2_t$ shear difference.

