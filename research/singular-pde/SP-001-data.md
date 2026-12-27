# A full-sphere shear prescription on the RSR past cone

## SP-001. Setup and hypotheses

**Status.** Definitions and geometric input for the lemmas below. The input concerns a given vacuum background. It is not a construction of the exterior or a claim that every RSR seed satisfies all the assumptions. For sources see SP-000.

Use a fixed double-null chart
\[
 {\bf g}=-2\Omega^2(du\otimes dv+dv\otimes du)
  +\gamma_{AB}(dx^A-b^Adu)(dx^B-b^Bdu)
\]
with regular outgoing parameter $v$ and $u=-r$. The initial faces are $H=\{v=0\}$, $C=\{u=-1\}$. A constant homothety normalizes the intersection radius coordinate. The frame is $e_4=\Omega^{-1}\partial_v$, $e_3=\Omega^{-1}(\partial_u+b)$. The projected null second forms are $\chi,\underline\chi$ with the RSR signs. Let
\[
 \tau=-\log r,\quad h=r^{-2}\gamma,\quad W=rb,\quad
 q=\Omega^2,\quad \mu=r^{2\kappa},\quad \ell=\log(\Omega/r^\kappa).
\]
Throughout, $\kappa\in(0,1/40)$ is the RSR lapse exponent. In an orthonormal screen frame introduce the dimensionless variables
\[
 A=r\Omega\chi=\tfrac12 Q I+Y,\qquad
 \bar A=r\Omega\underline\chi=\tfrac12\bar Q I+\bar Y,\qquad
 V=r\Omega\omega,\quad\bar V=r\Omega\underline\omega,\quad
 E=r\eta,\quad\bar E=r\underline\eta,\quad Z=(E-\bar E)/2.
\]
If indices are instead written in the $h$ coordinate basis, $Y=r^{-1}\Omega\hat\chi_{AB}$, $E=\eta_A$ and $\bar A=-h+\frac12(\partial_\tau+\mathcal L_W)h$. In particular $|Y|_h^2=r^2|\Omega\hat\chi|_\gamma^2$. The trace convention is $Q=r\Omega\operatorname{tr}\chi$.

Assume the actual traces obey the vacuum null equations on $H$ and have the following form for fixed tensor fields on the sphere:
\[
 h=h_0,\quad W=B,\quad\ell=\ell_0,\quad E=E_0,\quad
 \bar E=2d_x\ell_0-E_0,\quad (Q,Y)=\mu(Q_0,Y_0).
 \tag{1}
\]
Thus $\bar A=-h_0+\frac12\mathcal L_Bh_0$, $\bar Q=-2+D$, $D=\operatorname{div}_{h_0}B$, $\bar V=(\kappa-B\ell_0)/2$ there. Assume sufficiently many angular derivatives, of order $K$ as fixed below. Assume $h_0$ close to round, $\ell_0,B,E_0$ small, $Q_0$ close to 2, in these norms, with no smallness of $Y_0$. The proof only needs boundedness of $Y_0$ for each fixed background. These traces are geometric input. In particular the shear and torsion must obey the equations obtained with $\bar Y=\frac12(\mathcal L_B h_0)^{\rm tf}$, without a factor of two discrepancy.

On $C$ one can use an affine parameter up to an angle-dependent constant, so $\Omega(-1,v)=e^{\ell_0}$ in the collar. This follows by integrating the original lapse squared divided by its corner value along each generator. The resulting change of cut has differential equal to the identity at the corner. We assume this gauge on the initial data. The original cone shear, represented by its components in a screen frame parallel along $e_4$, is denoted $X_{\rm bg}(v)$ with $X_{\rm bg}(0)=Y_0$. Assume
\[
 X_{\rm bg}\in C^{0,s_0}_v C^k_x\quad\text{near }0 \quad(s_0>0),
 \tag{2}
\]
or only continuity for the continuous topology below. Here $k\le K-4$ is the order at which smallness of the perturbation is measured. The parallel screen frame means an isometric identification with the corner tangent bundle. No global tangent basis on the sphere is required.

## SP-002. A bound on the forward shift flow

**Status.** Proved under the seed estimates below. Depends on SP-001 for the notation and on the §4 RSR asymptotics as explicit assumptions. The calculation only needs the forward flow. A bound of the same strength for the inverse flow generally fails at the poles.

Let $F_t$ be the flow of $B$, $J_t$ its area Jacobian for $h_0$. For the seed subclass $0\le a\le1$, take $a=0$ on the two caps of radius $\gamma$ and $a=1$ on $[2\gamma,\pi-2\gamma]$. Put
\[
 \Lambda=\int_0^\pi a^2\sin\theta\,d\theta,\quad
 c=\frac{2-\Lambda}{4},\qquad
 (\sin\theta\,p)'=(a^2/2-\Lambda/4)\sin\theta.
\]
Take $p$ regular at the north pole. Assume
\[
 B=\epsilon\omega(\theta)\partial_\phi+
       \epsilon^2 p(\theta)\partial_\theta +L,\quad
 \omega'=a/\sin\theta,\quad
 \kappa=\epsilon^2\Lambda/16+o(\epsilon^2),
\]
\[
 \|L\|_{C^1}=o(\epsilon^2),\quad
 \|[\partial_\phi,L]\|_{C^0}=o(\epsilon^3),\qquad
 \|h_0-\mathring g\|_{C^1}=o(\epsilon).
 \tag{3}
\]
The limits here are at fixed seed and $\gamma$. These are low-order versions of the expansion in RSR exterior §4, Definitions 4.4–4.6 and the estimates around Lemma 4.11. Assume also $\|B\|_{C^{K+1}}\to0$ at fixed seed. Then
\[
 \sup D\le C\epsilon^2\gamma^2,\qquad
 \|D^j F_t\|_\infty\le C_{j,\epsilon}\exp(j\nu t),\qquad
 1\le j\le K,\quad t\ge0,\quad \nu=C\epsilon^2\gamma^2 ,
 \tag{4}
\]
where $C$ can be chosen universal for $\gamma$ small and $\epsilon$ sufficiently small depending on $\gamma$ and the seed.

**Proof.** The divergence of the rotation vanishes in the round metric. The change to the $h_0$ volume form contributes $o(\epsilon^2)$. Since $a^2/2-\Lambda/4\le c\le\sin^2\gamma$, the divergence bound follows. Write $d_N,d_S$ for the integrals of $(1-a^2)\sin\theta$ in the two transition caps of radius $2\gamma$ including the smaller polar caps. Each lies between $1-\cos\gamma$ and $1-\cos2\gamma$. On the band,
\[
 p=c(\cos y-\cos\theta)/\sin\theta,\qquad
 \cos y=(d_S-d_N)/(d_N+d_S).
\]
Indeed $\sin\theta\,p=c(1-\cos\theta)-d_N/2$. In particular $|\cos y|\le 3/5$ and $c\asymp\gamma^2$. On a fixed strip $|\theta-y|\le 1/10$, $|p'|\le C\gamma^2$. Its two boundaries point outwards under $B$. On $[\gamma,2\gamma]$ we have $\sin\theta\,p\le c(1-\cos2\gamma)-(1-\cos\gamma)/2<0$, and the reflected estimate holds in the south. The latitude outside the central strip and the two smaller caps therefore moves monotonically toward a cap with speed bounded below by a positive multiple of $\epsilon^2$ depending on $\gamma$. The total time in these transit regions is bounded by $C_\gamma/\epsilon^2$.

On the northern cap $p=-(\Lambda/4)\tan(\theta/2)$, so both $p'$ and $p\cot\theta$ are strictly negative and bounded away from zero. The rotation on the cap is Killing. The flow contracts the round norm there by the symmetric gradient estimate, including at the pole by continuity. Reflection gives the southern cap. Both caps are forward invariant. In the central strip, the variational matrix in the coordinates $(\Delta\theta,\epsilon\gamma^2\Delta\phi)$ has entries bounded by $C\epsilon^2\gamma^2$. For the upper right entry this uses $o(\epsilon^3)/(\epsilon\gamma^2)$ at fixed $\gamma$. Thus the first derivative has the asserted growth while an orbit remains in this strip. Each orbit passes successively through at most the central strip, a bounded transit interval and a contracting cap. The cost in the transit interval and from the nonorthogonal central norm is independent of $t$. This proves the first derivative bound for any flow interval. For $j\ge2$ differentiate the autonomous flow equation. The forcing involves products of lower derivatives of total order $j$, bounded by $C_{j,\epsilon}e^{j\nu t}$. Variation of constants against the first derivative bound on every subinterval closes the induction. One can do this in a Euclidean neighborhood using the radius-preserving extension of the flow to avoid transitions of coordinates. $\square$

Let $\mathcal U_t(x)$ be the isometry between the two trace-free symmetric tensor fibers along $F_t x$ given by parallel transport with the extra infinitesimal skew action of $\frac12(\nabla B-(\nabla B)^\dagger)$ on each covariant index, with the sign fixed by (6) below. Write
\[
 {\mathcal T}_t f(x)=J_t(x)^{1/2}\mathcal U_t(x)^{-1} f(F_t x).
 \tag{5}
\]
This is an $L^2(h_0)$ isometry and satisfies $\mathcal T_{t+s}=\mathcal T_t\mathcal T_s$. For $j\le K-1$,
\[
 \|\mathcal T_t f\|_{C^j}\le C_{j,\epsilon}
       e^{(j\nu+\frac12\sup D)t}\|f\|_{C^j}.
\]
Indeed $\log J_t=\int_0^t D(F_sx)\,ds$ and its derivatives of order $l\ge1$ cost $C_{l,\epsilon}e^{l\nu t}$. For the isometry, embed the tensor bundle isometrically in a trivial Euclidean bundle using a finite partition by squares and local orthonormal frames. A metric transport along the flow extends to an ambient skew evolution by choosing a metric transport in the orthogonal complement. Differentiate that evolution in $x$. Its propagator has norm one, and the inhomogeneous terms at order $l$ are bounded by $C_{l,\epsilon} e^{l\nu t}$ by induction. Integrating gives the same bound for the derivatives of the isometry and its transpose. The chain and product rules prove the estimate. For each fixed $j$ a second, rougher bound with a uniform prefactor and growth $e^{t/8}$ follows directly by commuting the transport with $j$ angular derivatives and taking $\|B\|_{C^{j+1}}$ small. This latter estimate does not use (3).

For the geometric sign, the homogeneous equation for $Y=r^{-1}\Omega\widehat\chi_{AB}$ in coordinate components on the frozen geometry (1) is
\[
 \partial_\tau Y+\nabla_B Y+
    \mathcal A_B Y+\tfrac12 D\,Y=0,
 \qquad (\mathcal A_BY)_{ij}=a_i{}^k Y_{kj}+a_j{}^k Y_{ik},
 \quad a_i{}^k=\tfrac12(\nabla_i B^k-\nabla^k B_i).
 \tag{6}
\]
In fact the two symmetric gradient terms in $\mathcal L_B$ cancel the two actions of $\frac12 h_0^{-1}\mathcal L_B h_0$ from the projected incoming derivative. The trace contributes $D/2$ after the factor $r^{-1}$. Thus (5) maps a terminal value at time $t$ to its initial value. In particular there is no cost from differentiating the inverse flow for a pulse prescribed at the terminal sphere.

## SP-003. Actual outgoing data

**Status.** Proved for the characteristic data in SP-001 with the estimates of SP-002. No spacetime evolution used. Let $K$ be any required finite order. Reduce $\gamma$ first and then $\epsilon$ so the exponent in (5) is at most $\sigma=\kappa/8$ through all required orders. Set
\[
 R=e^{-T},\quad \beta_*=\tfrac32\kappa,\quad
 \delta=R^{1+\beta_*},\quad z=v/\delta,\quad
 a_R=R^{\kappa/4},\quad
 \frac{\delta}{R} a_R^2=R^{2\kappa}.
 \tag{7}
\]
Use a nonnegative smooth energy target $m$ with smooth square root. The case $m$ constant $4$ will suffice. Take smooth sections $S_i$ of the trace-free symmetric tensor bundle with $\sum|S_i|_{h_0}^2=1$. Choose local unit sections multiplied by a subordinate smooth partition by squares. With finitely many disjointly supported real functions $\psi_i\in C^\infty_c(0,1/2)$ orthonormal in $L^2(0,1)$, set
\[
 P(z,x)=\sqrt{m(x)}\sum_i\psi_i(z) S_i(x),\qquad
 \int_0^1 |P(z,x)|^2dz=m(x).
\]
The profiles can each have zero mean. Fix a smooth cutoff $c_1$ zero before $1/2$ and equal to 1 near 1. For $0\le v\le\delta$ prescribe in the corner bundle
\[
 X_R(v)=Y_0+\mathcal T_T\big(a_R P(z)+R^{2\kappa} c_1(z)L_0\big)
 \tag{8}
\]
for a fixed tensor $L_0$. In particular there is no initial jump. The optional tensor $L_0$ will control the post-pulse shear. For any fixed number of $z$ derivatives,
\[
 \|X_R(\delta z)-Y_0\|_{C^l_z C^k_x}
     \le C_{\epsilon,l,k}R^{\kappa/8}.
\]
On $[\delta,2\delta]$ blend the constant continuation near $z=1$ smoothly to $X_{\rm bg}(v)$ and use $X_{\rm bg}$ beyond. By (2), for $s<\min(s_0,\kappa/(8(1+\beta_*)))$,
\[
 \|X_R-X_{\rm bg}\|_{C^{0,s}_v C^k_x}
  \le C_\epsilon\left(R^{\kappa/8}\delta^{-s}+
                      \delta^{s_0-s}\right)\longrightarrow0 .
\]
This follows by splitting differences at distance $\delta$, and using the rescaled seminorm within the blend. With only continuity in (2) the supremum norm still tends to zero. The pulse part has $\dot H^{1/2}_v C^k_x$ size $O_\epsilon(R^{\kappa/8})$ under a smooth cutoff and zero extension, by scale invariance of the difference quotient. For the background subtraction the corresponding zero-extension conclusion also holds if $\|\partial_v X_{\rm bg}\|_{C^k_x}\lesssim v^{s_0-1}$ with $0<s_0\le1$. For $0<w<v$ split at $w=v/2$. The far and near diagonal integrals with kernel $(v-w)^{-2}$ are each $O(\int_0^{2\delta}v^{2s_0-1}dv)$ by the value and derivative bounds respectively. The exterior interaction at $v=0$ uses the same integral, and at $2\delta$ the cutoff vanishes smoothly.

To realize (8), solve along $C$ in the parallel screen frame, with $h(0)=h_0$, $Q(0)=Q_0$, $e(0)$ the identity isometry and $\ell=\ell_0$:
\[
 \partial_v Q=-Q^2/2-|X_R|^2,\qquad
 \partial_v e_a=-\big(\tfrac12 Q\delta_a^b+(X_R)_a{}^b\big)e_b,
 \qquad h(e_a,e_b)=\delta_{ab}.
\]
Here $e_a$ is the moving orthonormal basis of $h$, with the equations interpreted on overlapping corner frames. These equations are equivariant under orthogonal frame changes independent of $v$. They give $\tfrac12\partial_v h=\Omega\chi$ and the outgoing Raychaudhuri constraint. Positivity up to any fixed compact subcone with regular background follows by ordinary differential equation stability. Keep the incoming intrinsic data and corner torsion fixed. The other cone quantities are then obtained by their triangular constraint equations. In particular this realizes genuine characteristic data, with metric and first outgoing derivative close in the corresponding norms on compact intervals. One may continue using the original lapse outside the collar. In a global affine parameter with background area factor $p_{\rm bg}\asymp 1+v$ and $p'_{\rm bg}\to l(x)>0$ uniformly, the same normalized shear beyond the collar gives exactly
\[
 p_R(v)=p_{\rm bg}(v)\left(c_R(x)+d_R(x)
        \int_{2\delta}^v p_{\rm bg}(w)^{-2}\,dw\right).
\]
Indeed both factors solve $p''=-|X|^2p/2$ and $c_R\to1$, $d_R\to0$ by the corner estimates. Hence no area zero occurs anywhere on that cone for small $R$. This argument alone neither matches its full transverse data beyond the collar nor proves all asymptotic flatness conditions.

**Remaining dependency.** Replacing the outgoing datum by (8) is small in weak and low Hölder norms, while it can be large in stronger norms. It does not directly give a perturbation of smooth spacelike Cauchy data. The terminal pulse exists on the frozen cone by (6). The nonlinear development to this terminal scale is the topic of SP-004–SP-008.

