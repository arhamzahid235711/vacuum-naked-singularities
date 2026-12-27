# GC-001. Double-null uniqueness with bounded shears

**Status.** Proved here in a fixed gauge. This does not address geometric uniqueness for arbitrary rough Cauchy developments.

**Inputs.** Use the conventions of Rodnianski and Shlapentokh-Rothman, arXiv:1912.08478v2, §2.1, (2.1)–(2.5), (2.7), (2.9)–(2.14), (2.17)–(2.21), with bars below denoting their underlines. These formulas were checked against the PDF. The argument uses the renormalized curvature and angular elliptic estimates familiar from Luk and Rodnianski, arXiv:1301.1072v2 and 2009.08968v1. It does not require any Bianchi equations beyond the identities derived below. For related work in a different class see Zhou, *Trapping the vacuum naked singularity*, §19. No novelty claim is intended.

## Class and assertion

On a finite closed rectangle $[a,A]\times[c,C]\times S^2$ set
\[
 g=-2\Omega^2(du\otimes dv+dv\otimes du)
       +\gamma_{AB}(d\vartheta^A-b^Adu)(d\vartheta^B-b^Bdu).
\]
Write $U=\partial_u+\mathcal L_b$ on angular tensors and $V=\partial_v$. Use $D$ for a reference round connection, $\nabla$ for the angular connection of $\gamma$, $K$ for its Gauss curvature, and $d$ for angular exterior differentiation. Set
\[
 X=\hat\chi,\quad Y=\widehat{\bar\chi},\quad
 \theta=\operatorname{tr}\chi,\quad \bar\theta=\operatorname{tr}\bar\chi,
 \qquad \eta=\zeta+d\log\Omega,\quad \bar\eta=-\zeta+d\log\Omega.
\]
Take continuous $\gamma,b,\Omega$ with $\gamma$ uniformly positive definite and $\Omega$ bounded below by a positive constant. Require $\gamma,b,\log\Omega,\chi,\bar\chi,\omega,\bar\omega,\eta,\bar\eta$ bounded in $L^\infty_{u,v} H^s(S^2)$ for $s\ge 7$ and the above list of null equations distributionally, eliminating $\rho,\beta,\bar\beta$ by Gauss and Codazzi. In particular
\[
 V\gamma=2\Omega\chi,\quad U\gamma=2\Omega\bar\chi,\quad
 Vb=-4\Omega^2\zeta^\sharp,\quad V\log\Omega=-2\Omega\omega,\quad
 U\log\Omega=-2\Omega\bar\omega.
\]
Impose $\gamma,\Omega$ on both initial null faces, $b$ on $v=c$ and $\zeta$ at the corner. Then there is at most one metric in this class. The same holds with both orientations reversed. Bounded jumps in $Y,\bar\omega$ across a face $u=\mathrm{const}$, or in $X,\omega$ across $v=\mathrm{const}$, are permitted.

## Proof

**Regularity and traces.** Differentiations in the angular variables may be taken weakly in a finite atlas. A function and a distributional directional derivative in $L^\infty_{u,v}H^j$ admit, for almost every value of the other variable, the absolutely continuous representative given by integration of that derivative. This follows from the one-dimensional Bochner fundamental theorem by testing against a countable dense set of angular functions and applying Fubini. For $U$ first subtract $\mathcal L_b$, losing at most one available angular derivative. Two bounded coordinate derivatives give joint Lipschitz continuity at that lower angular order.

In particular $\gamma,\log\Omega$ are jointly Lipschitz into $H^{s-1}$. The equations for $\eta$ along $V$ and for $\bar\eta$ along $U$, together with $\eta+\bar\eta=2d\log\Omega$, give both derivatives of each torsion form in $L^\infty H^{s-2}$. Integrate $Vb$ from the prescribed incoming shift. Both expansions are jointly Lipschitz into $H^{s-2}$ by the direct and cross Raychaudhuri equations. The quantities $(\chi,\omega)$ have bounded $u$ derivatives into $H^{s-2}$ and $(\bar\chi,\bar\omega)$ have bounded $v$ derivatives there. For the former pair their trace at $u=a$ is determined by the $v$ derivative of the prescribed $\gamma,\Omega$ on $u=a$. Indeed, integrate their defining equations against a test function of $v$ and pass to $u=a$ by bounded convergence. The second pair has the corresponding trace at $v=c$ using the prescribed $b$ there.

**First-order variables.** Define
\[
 p=\Omega\theta,\quad \bar p=\Omega\bar\theta,\quad
 P=\Omega^{-1}\theta,\quad \bar P=\Omega^{-1}\bar\theta,
\quad
 Z=\operatorname{div}(\Omega X)-\tfrac12dp,\quad
 \bar Z=\operatorname{div}(\Omega Y)-\tfrac12d\bar p.
\]
Let $T=\operatorname{curl}\eta=-\operatorname{curl}\bar\eta$ with $\operatorname{curl}\xi=\epsilon^{AB}\nabla_A\xi_B$, and set $\mu=K-\operatorname{div}\eta$, $\bar\mu=K-\operatorname{div}\bar\eta$. The exact torsion and optical equations are
\[
 V\eta=Z+p\bar\eta,\qquad U\bar\eta=\bar Z+\bar p\eta,\qquad
 VP=-|\chi|^2,\qquad U\bar P=-|\bar\chi|^2.
\]
For example, $V\eta=\Omega\chi\cdot\bar\eta-\Omega\beta$ by converting projected to Lie derivatives. Substitute Codazzi and $\bar\eta=d\log\Omega-\zeta$. The two cross equations give
\[
 Up=\Omega^2(-2K+2\operatorname{div}\eta+2|\eta|^2-\theta\bar\theta),
\qquad
 V\bar p=\Omega^2(-2K+2\operatorname{div}\bar\eta+2|\bar\eta|^2-\theta\bar\theta).
\]
On $u=a$, $V\eta=Z+p(2d\log\Omega-\eta)$ determines $\eta,\bar\eta$ from the corner, and $V\bar p$ determines $\bar p$ from the corner. On $v=c$ the analogous equations for $U\bar\eta$ and $Up$ determine both torsions and $p$. These integral equations hold on the edges by taking interior limits, using the one-sided traces just established and integration in the other variable. This fixes $K,T,\mu,\bar\mu$ there as well. All angular derivatives of these traces needed below follow by weak angular differentiation.

**Principal equations.** Introduce the following lists of unknowns, which specify the energies and the precise meaning of a lower order error.
\[
 \begin{aligned}
 A_0&=(\Omega X,\bar P,d\bar P,\bar\mu,\bar\eta,\omega),\\
 B_0&=(\Omega Y,P,dP,\mu,\eta,\bar\omega,\gamma,D\gamma,b,Db,\Omega),\\
 F&=(A_0,B_0,Z,\bar Z,K,T).
 \end{aligned}
\]
Write $\mathcal R$ for any smooth algebraic expression in $F$, the uniformly bounded inverses and $D(\Omega X),D(\Omega Y),D\eta,D\bar\eta$, with fixed smooth background coefficients. In particular $D\Omega$ is available from $\eta+\bar\eta$. No derivatives of $\omega,\bar\omega$ are allowed in $\mathcal R$.

The required system is
\[
\begin{array}{ll}
 UA_0=\mathcal R, &VB_0=\mathcal R,\\
 UZ=\Omega^2(dK+JdT)+\mathcal R,&
 V\bar Z=\Omega^2(dK-JdT)+\mathcal R,\\
 VK=\operatorname{div}Z+\mathcal R,&UK=\operatorname{div}\bar Z+\mathcal R,\\
 VT=\operatorname{curl}Z+\mathcal R,&UT=-\operatorname{curl}\bar Z+\mathcal R ,
\end{array}
\]
where $JdT=(-\partial_2T,\partial_1T)$ in an oriented orthonormal frame. To check that every omitted term has the asserted order, proceed as follows.

1. In Lie form the mixed shear equations read
\[
 U(\Omega X)=\Omega^2(\nabla\widehat\otimes\eta)+F_0,\qquad
 V(\Omega Y)=\Omega^2(\nabla\widehat\otimes\bar\eta)+\bar F_0.
\]
The algebraic terms $F_0,\bar F_0$ involve only $\gamma^{\pm1},\Omega,\chi,\bar\chi,\eta,\bar\eta$. Indeed $U\Omega=-2\Omega^2\bar\omega$ cancels the $2\bar\omega X$ term and converting projected to Lie derivatives adds only contractions with $\Omega\bar\chi$. The same calculation applies to $V$. In particular the first angular derivative of each remainder is allowed. This cancellation explains why the lapse factor belongs *inside* the divergence in $Z$.
2. The angular connection variation for $U$ acting by Lie transport is the first variation of the Levi-Civita connection in direction $2\Omega\bar\chi$, by naturality under angular diffeomorphisms. Explicitly it is $\gamma^{CD}(\nabla_A(\Omega\bar\chi)_{BD}+\nabla_B(\Omega\bar\chi)_{AD}-\nabla_D(\Omega\bar\chi)_{AB})$. For $V$ replace $\bar\chi$ by $\chi$. Thus commutators of either derivative with divergence or curl on these fields have the permitted order. The same conclusion follows by differentiating in a transported angular frame.
3. The scalar curvature variation gives the exact formula $VK=\operatorname{div} Z-pK$ since $V\gamma=2\Omega\chi$. Likewise $UK=\operatorname{div}\bar Z-\bar pK$. Taking curls in the torsion equations gives the two $T$ equations. Taking divergences instead proves the required cancellations in $V\mu,U\bar\mu$.
4. Applying $U$ to $Z$ now leaves precisely $\Omega^2(\operatorname{div}(\nabla\widehat\otimes\eta)-d\operatorname{div}\eta+dK)$ modulo $\mathcal R$. In a normal angular frame the second derivative terms on $\eta$ are $Jd\operatorname{curl}\eta$, and the commutators are contractions of $K$ with $\eta$. This proves the $Z$ equation. Applying $V$ to $\bar Z$ gives the opposite curl sign.
5. Commuting $d$ with $VP$ and $U\bar P$ needs only first derivatives of the second fundamental forms. The two mixed lapse equations are algebraic after eliminating $\rho$. Applying $D$ to $V\gamma,Vb$ produces only permitted derivatives. This completes the list.

All formulas hold in distributions with the differentiability imposed above. In particular one never differentiates $X$ in $v$ or $Y$ in $u$. The variations in items 2 and 3 are chain rules for the smooth angular metric operations on uniformly positive $H^{s-1}$ metrics, and may alternatively be computed in local components. The time derivatives used in the energy identities are bounded at least in angular $L^2$.

**Elliptic bound on each sphere.** For two solutions write $\delta$ for the difference and use $\gamma_1$ in all norms. The div-curl estimate for one-forms, and the estimate for divergence on trace-free symmetric two-tensors, have right sides bounded by the $L^2$ norm of the operator and a constant times the $L^2$ norm of the unknown. Both estimates follow from integration by parts and commuting angular derivatives. For a one-form $\xi$ the identity is $\int (|\operatorname{div}\xi|^2+|\operatorname{curl}\xi|^2)=\int (|\nabla\xi|^2+K|\xi|^2)$. For a trace-free symmetric tensor $h$ one has $2\int|\operatorname{div}h|^2=\int (|\nabla h|^2+2K|h|^2)$, obtained by using $|\nabla_A h_{BC}-\nabla_B h_{AC}|^2=2|\operatorname{div}h|^2$ in a normal frame and integrating by parts. $K$ is bounded. Apply these estimates to $\delta\eta,\delta\bar\eta$ and to the $\gamma_1$-trace-free projections of $\delta(\Omega X),\delta(\Omega Y)$. The discarded trace and its first derivative are bounded in $L^2$ by $C\|(\delta\gamma,D\delta\gamma)\|_2$ since the individual tensors are trace-free in their own metrics. The differences of the div and curl operators applied to the second solution satisfy this same bound. The identities defining $Z,\bar Z,T,\mu,\bar\mu$, and $p=\Omega^2P$, now give
\[
 \|D\delta(\Omega X),D\delta(\Omega Y),D\delta\eta,D\delta\bar\eta\|_2
 \le C\|\delta F\|_2,\qquad
 \|\delta\mathcal R\|_2\le C\|\delta F\|_2 .
\]
The second inequality uses the uniform angular bounds and the mean value inequality. Moving $U_1-U_2=\mathcal L_{\delta b}$ acting on the second solution to the right also gives this estimate. Differences of coefficients of principal derivatives act on fixed, bounded first derivatives of the second solution.

**Energy.** Put $E_0=\int\Omega_1^2(|\delta K|^2+|\delta T|^2)dA_1$ and define
\[
 E_u=\|(\delta A_0,\delta Z)\|_2^2+E_0,\qquad
 E_v=\|(\delta B_0,\delta\bar Z)\|_2^2+E_0 .
\]
The differentiated integrals with $U_1$ and $V$ incur only bounded metric and volume derivatives. The integral of the angular Lie derivative of a density vanishes. Pair the $Z$ equation with the two $V$ equations for $K,T$ and the $\bar Z$ equation with the two $U$ equations. Integration by parts cancels the top order terms by
\[
 \int(\langle Z,df+Jdh\rangle+ f\operatorname{div}Z+h\operatorname{curl}Z)\,dA=0.
\]
When the derivative hits $\Omega_1^2$ the error is bounded by $C(E_u+E_v)$. Hence
\[
 \partial_u E_u+\partial_v E_v\le C(E_u+E_v)
\]
in the integrated sense. The traces above give $E_u(a,v)=0$ and $E_v(u,c)=0$ almost everywhere. Multiply by $\exp[-(C+1)(u+v)]$ and integrate on the rectangle. The two future boundary terms are nonnegative, forcing the integral of the weighted energy to vanish. Continuity of the metric coefficients proves equality everywhere. Reversing both null directions proves the backward version. $\square$

**Scope.** A union of coordinate rectangles based at the same corner has a unique metric in this class by the overlap argument. This says nothing about whether every possible geometric extension admits these optical coordinates. In particular a coordinate boundary need not be a geometric singularity.
