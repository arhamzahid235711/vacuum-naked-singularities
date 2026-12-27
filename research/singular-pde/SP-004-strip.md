# Vacuum evolution on a shrinking rectangle

This local proof draft separates its mathematical inputs, estimates and outstanding checks. The strip reaches $u=-R$ and $0\le v\le R^{1+3\kappa/2}$. The estimates concern angular regularity in the coordinates of SP-001. They give no uniform bound for arbitrarily high derivatives in physical $v$. Here $C_\epsilon$ may depend on the fixed background but never on $R$.

## SP-004. The scaled first-order system

**Status.** Differential identities for smooth vacuum metrics. Dependencies are the notation of SP-001 and the vacuum null equations (RSR exterior §2). Using a frame transported along $v$ avoids a derivative of the shift in the highest angular commutators.

Set
\[
 d=\delta/r,\quad z=v/\delta,\quad X=\partial_\tau+W,\quad
 q=\mu e^{2\ell},\quad \mu=r^{2\kappa}.
\]
The symbol $d$ here is a scalar. Angular exterior differentiation is written $d_x$. Use a physical orthonormal screen frame $E_a^{\rm fr}$ parallel for the projected derivative in $z$, initialized as $r^{-1}$ times a fixed local $h_0$ frame. The vector fields $e_a=rE_a^{\rm fr}$ are $h$-orthonormal. Work equivalently on the fixed corner bundle with a smooth reference connection for commuting angular derivatives and for integration. Denote the components of the angular connection in this frame by $\Gamma$ and the skew action of the projected derivative along $X$ by $M$. Subtraction of the fixed connection, including its value on $W$, makes these connection differences tensors. Write
\[
 D_\tau=r\Omega\nabla_3=X+M,\qquad D_z=\delta\Omega\nabla_4=\partial_z,
 \qquad D_x=r\slashed\nabla=e\partial_x+\Gamma.
\]
These equalities act on components in physical orthonormal frames. On the right the fixed connections may be inserted, with the corresponding change in $M,\Gamma$. Introduce the dimensionless curvature components
\[
 H_4=d r^2 q\,\alpha,\quad B_4=r^2\Omega\beta,\quad
 P_c=r^2q(\rho,\sigma),\quad B_3=r^2\Omega\underline\beta,
 \quad H_3=r^2q\underline\alpha .
 \tag{9}
\]
The extra factor $d$ is only on $\alpha$. In particular large physical $\alpha$ is permitted.

The following connection equations contain no angular derivative of unknowns on the right:
\[
\begin{aligned}
 \partial_z Q&=-d(Q^2/2+|Y|^2+4VQ),&
 \partial_z Y&=-H_4-d(Q+4V)Y,\\
 \partial_z E&=-d[A(E-\bar E)+B_4],&
 \partial_z\bar V&=d[P_{c,\rho}/2+q(|E|^2/2-E\cdot\bar E)],\\
 \partial_z\ell&=-2dV,&
 \partial_z W&=-4dq Z^{\sharp_h},\\
 \partial_z e_a&=-d A_a{}^b e_b,\\
 D_\tau\bar Q&=-\bar Q-\bar Q^2/2-|\bar Y|^2-4\bar V\bar Q,&
 D_\tau\bar Y&=-(1+\bar Q+4\bar V)\bar Y-H_3,\\
 D_\tau\bar E&=-\bar E-\bar A(\bar E-E)+B_3,&
 X V&=-V+P_{c,\rho}/2+q(|\bar E|^2/2-E\cdot\bar E).
\end{aligned} \tag{10}
\]
The equations for $\Gamma,M$ have the following source types, where juxtaposition on the right means fixed linear combinations of contractions, with bounded coefficients in the fixed frame:
\[
 \partial_z\Gamma=d\,O(B_4+A\bar E+A\Gamma+A),\qquad
 \partial_z M=d\,O(P_c+q E\bar E+q Z\Gamma+q Z).
 \tag{11}
\]
Indeed differentiate the projected screen connection using $D_z E_a^{\rm fr}=0$. Its curvature is the ambient curvature projected to the screen plus the commutator of the two normal parts of the second fundamental operators. For $(\partial_z,e_a)$ the ambient term is $\delta r\Omega\,{\bf R}_{4abc}=O(dB_4)$ by the vacuum algebraic symmetries. The normal product uses $D_{e_4}e_3$ and $\chi$, hence is $O(d A\bar E)$. The bracket $[\partial_z,e_a]=-d A_a{}^b e_b$ accounts for the frame term. For $(\partial_z,X)$ the ambient term is $\delta r q\,{\bf R}_{43ab}=O(dP_c)$, the normal product uses $\eta,\bar\eta$, and $[\partial_z,X]=-4dq Z^{\sharp_h}$. Terms from the fixed reference connection are of the indicated types. In particular (11) contains no gradient of $A,W$, or $Z$.

Here is a source table for the Bianchi equations. Consecutive pairs have mutually negative adjoint sphere symbols, using the trace-free symmetrized gradient with factor $1/2$ in the tensor energy. Write $L$ for any bounded linear combination of $1,\bar A,\bar V$, $L'$ for a linear combination of $A,V$, and $U$ for $E,\bar E,Z$ and their fixed linear combinations. Each expression in the last column represents a sum of algebraic contractions. Signs in this column are irrelevant to the estimates.

| Field and direction | Principal angular term | Remaining source types |
|---|---|---|
| $D_\tau H_4$ | $dq\,D_x B_4$ | $L H_4+d Y P_c+dq U B_4$ |
| $\partial_z B_4$ | $D_x H_4$ | $d L' B_4+U H_4$ |
| $D_\tau B_4$ | $D_x P_c$ | $L B_4+Y B_3+ U P_c$ |
| $\partial_z P_c$ | $dq\,D_x B_4$ | $d L'P_c+\bar Y H_4+dq U B_4$ |
| $D_\tau P_c$ | $q\,D_x B_3$ | $L P_c+Y H_3+q U B_3$ |
| $\partial_z B_3$ | $d\,D_x P_c$ | $d(L' B_3+\bar Y B_4+U P_c)$ |
| $D_\tau B_3$ | $D_x H_3$ | $L B_3+U H_3$ |
| $\partial_z H_3$ | $dq\,D_x B_3$ | $d(L'H_3+\bar Y P_c+q U B_3)$ |

For example $r^3\Omega^3d\,\hat\chi\rho=dYP_{c,\rho}$ and $\delta r^2\Omega^3\underline{\hat\chi}\alpha=\bar Y H_4$. The angular derivatives of powers of $\Omega$ give $d_x\ell=(E+\bar E)/2$, so the table has no inverse lapse. With the star convention of RSR §2, in row order the operators after removal of scalar factors are
\[
 \nabla\widehat\otimes,\quad {\rm div},\quad
 (\rho,\sigma)\mapsto\nabla\rho+{}^*\nabla\sigma,\quad
 B\mapsto({\rm div}B,-{\rm div}\,{}^* B),\quad
 B\mapsto(-{\rm div}B,-{\rm div}\,{}^* B),\quad
 (\rho,\sigma)\mapsto-\nabla\rho+{}^*\nabla\sigma,\quad
 -{\rm div},\quad -\nabla\widehat\otimes.
\]
For instance $\int T\cdot(\nabla\widehat\otimes B)=-2\int({\rm div}T)\cdot B$ for trace-free symmetric $T$. A fixed measure in place of the current sphere measure changes only bounded zero-order terms. The two transport equations for each middle curvature variable are both used. This is an energy estimate on vacuum solutions. One cannot freely prescribe every field on both axes.


## SP-005. Uniform formal approximation

**Status.** Formal coefficient calculation and residual estimate. Depends on SP-001–SP-004. This step uses a dummy parameter with the chosen profile held fixed. It requires no smooth dependence of the exact solution on that parameter.

Take a fixed approximation order $n\ge4$ and an angular Sobolev order $m\ge12$. Require sufficiently many derivatives of the traces and of $\mathcal T_t$ in SP-002. For definiteness budget $100(n+m+30)$ derivatives and take the seed thresholds after these orders are fixed. Hold the profile (8) fixed as a function of $(z,x)$. Temporarily replace $\delta$ by a formal variable $s$ and $d$ by $s/r$. Seek expansions in $(s/r)^j$, with $X(s/r)^j=j(s/r)^j$. We will evaluate at $s=\delta$. Construct the coefficients a finite number of orders beyond $n$ to allow differentiation or division by $s/r$ in geometric identities.

In the following group of equations the covector $E$ and metric $h$ are in angular coordinates, while $Y$ can be in the moving frame. The metric equation and frame equation agree. The auxiliary fields on the right are
\[
 \bar A=-h+\tfrac12(\partial_\tau+\mathcal L_W)h,\quad
 \bar V=(\kappa-X\ell)/2,\quad \bar E=2d_x\ell-E,\quad
 Z=E-d_x\ell .
\]
Use
\[
\begin{aligned}
 \partial_z h&=d(Qh+2Y),\qquad \partial_z e_a=-d A_a{}^b e_b,\\
 \partial_z Q&=-d(Q^2/2+|Y|^2+4VQ),\qquad
 \partial_z\ell=-2d V,\qquad \partial_z W=-4dq Z^{\sharp_h},\\
 \partial_z E&=d[{\rm div}_hY-\tfrac12d_x Q+Q\bar E],\\
 D_\tau Y+(1+\bar Q/2)Y
    &=q(\nabla_h\widehat\otimes E+E\widehat\otimes E)
        -\tfrac12 Q\bar Y,\\
 X V+V
    &=q\left(|\bar E|^2/2-E\cdot\bar E-K_h/2\right)
      +\tfrac14 Y\cdot\bar Y-\tfrac18 Q\bar Q .
\end{aligned} \tag{12}
\]
Here the mixed-index conversion of the coordinate $E$ equation is essential. In frame components the Codazzi identity is
\[
 B_4=-{\rm div}_hY+\tfrac12 d_xQ+Y\bar E-\tfrac12 Q\bar E .
\]
Converting $\partial_z E$ in (10) to covariant coordinate components adds $d A E$, giving the equation in (12). The connection in $D_\tau$ is computed from the moving frame and metric. Its local matrix is obtained by differentiating $e_a$ along $X$, subtracting $e_a^C\partial_C W^A$, and adding $(\bar A^\sharp+I)e_a$. Only the first group of fields enters. The corner frame at $z=0$ is independent of $\tau$ in the rescaled variables.

Give the first group its $z=0$ values (1), the frame equal to the identity, and all positive coefficients of that group zero there. At $\tau=0$ prescribe $Y=X_R(\delta z)$ as the fixed given function of $z$, and $V=0$, with no positive-order coefficients there. At order $j$, all the $z$ equations have right sides determined by orders through $j-1$, owing to their explicit $d$. Integrate first in $z$. Next solve the $Y$ equation at order $j$ in $\tau$. Its operator is (6) plus $j$, and the known inhomogeneity uses the first group through order $j$ and $Y$ through order $j-1$. Finally solve for $V$ with transport operator $\partial_\tau+B+1+j$. The leading fields are exactly (1) in the first group and
\[
 Y^{[0]}=\mu Y_0+\mathcal T_{T-\tau}(a_R P(z)+R^{2\kappa}c_1(z)L_0),
 \tag{13}
\]
where (1) solves the inhomogeneous frozen shear equation. No transport of a general nonzero pulse by $F_{-\tau}$ is estimated here.

All coefficients through any fixed order are bounded in the required angular norms by $C_\epsilon$ independently of $T$. To verify this at order zero use (5), (7), and the integrable semigroup for $V$. In particular $\|Y^{[0]}\|_{C^j}\le C_\epsilon(\mu+R^{\kappa/8})$ at every time. Commuting the frozen transports through a fixed number of angular derivatives costs a growth rate at most $1/4$ if $B$ is sufficiently small in the indicated norms. This follows by differentiating along each characteristic and using the skewness of the undifferentiated action. For $j\ge1$ the positive damping $j$ or $1+j$ therefore bounds the solution by the supremum norm of the inhomogeneity with a constant independent of the length of the interval. The $z$ integrations have length at most one. Mixed $\partial_\tau$ derivatives are estimated by the same equations. In a derivative count treating $\partial_\tau,\partial_z,\partial_x$ equally, the first group at order $j$ uses at most one angular derivative of earlier coefficients, the $Y$ equation at most one derivative of that group, and $V$ at most two. When commuting $\partial_\tau$ one may differentiate the transport itself, whose leading time-independent coefficients have zero $\partial_\tau$ derivative. The initial values of the commuted transport at $\tau=0$ are obtained by trading a time derivative for at most one space derivative in the equation. A loss of ten derivatives per coefficient suffices, with a further fixed reserve for curvature and residuals.

**Why the formal metric is vacuum.** This compatibility step is needed before comparing Bianchi energies. In the original null variables write $N=\partial_u+b$, $L=\partial_v$, $T_c=q\,{\rm tr}_\gamma{\bf Ric}_{AB}$ and $S_c={\bf Ric}(N,L)$. Use $\mathcal R_{4A}={\bf Ric}(L,\partial_A)$ and similarly for $3$. The equations (12) impose
\[
 {\bf Ric}_{LL}=0,\qquad \mathcal R_{4A}=0,\qquad
 q\,{\bf Ric}^{\rm tf}_{AB}=0,\qquad T_c+S_c=0 .
\]
Indeed these are respectively the outgoing Raychaudhuri equation, the covariant torsion equation, the trace-free incoming transport of the outgoing shear, and the mixed lapse equation after eliminating the sphere trace of Ricci. For the last identity use
\[
 \partial_z\bar V=d(XV+V+2q Z\cdot d_x\ell)
\]
obtained by commuting $\partial_z$ with $X$. It converts the $|\bar E|^2/2$ term to $|E|^2/2$. The equations with Ricci sources may also be checked in Zhou §5, Lemma on identities for double-null metrics, using the unscaled variables. These are identities for an arbitrary double-null metric before vacuum is imposed.

The contracted Bianchi identities with the preceding components zero give first
\[
 \partial_v T_c+(4\Omega\omega+\Omega\operatorname{tr}\chi)T_c
       =-(\Omega\operatorname{tr}\chi) S_c,
\]
hence $\partial_z T_c=-4d V T_c$. The value on $z=0$ vanishes by the incoming transport of $Q$ in the background. Thus $T_c=S_c=0$. The angular and incoming components of the contracted identities now reduce successively to
\[
 \partial_z\mathcal R_{3A}=-d Q\,\mathcal R_{3A},\qquad
 \partial_z{\bf Ric}_{NN}=-d Q\,{\bf Ric}_{NN}
\]
after the preceding quantities have vanished. Their initial values vanish by the incoming torsion and Raychaudhuri constraints. Every statement is coefficientwise. Powers of $d^{-1}$ from $\partial_v$ are handled by constructing extra coefficients before truncation. In particular $(s/r)^{-1}\partial_z(h,\ell,W)$ is a regular formal series, as are (9) using Raychaudhuri, Codazzi, Gauss, the torsion curl identity and the incoming shear equation. The scaled outgoing component is simply $H_4=-\partial_zY-d(Q+4V)Y$. This proves compatibility with (9)–(11) and the Bianchi table to the retained orders.

Let $U^a$ denote the individual field expansions truncated through $j=n-1$, with $s=\delta$. They need not jointly define an exact metric. Each residual in (10), (11) and the Bianchi table is bounded by $C_\epsilon d^n$ through $m$ angular derivatives. This follows by Taylor remainders of the smooth bounded algebraic operations on frames and the uniform coefficient bounds. The scaled system contains no inverse $q$ except for logarithmic derivatives that have already been replaced by connection fields. The angular coefficients and $X$ in a residual are computed from the approximate fields themselves.

On $z=0$ the needed incoming values are exact. More explicitly $B_4,P_c,B_3,H_3$ there follow from the trace fields by the two Codazzi equations, Gauss, curl and incoming shear transport. At $\tau=0$ the needed values of $\bar A,\bar E,V,H_4,B_4,P_c,B_3$ match the actual constrained data with error $O_\epsilon(\delta^n)$ through $m$ derivatives. To see this, solve the outgoing Raychaudhuri and frame ODEs, then the torsion ODE, and then the cross transport of $\bar A$ using Gauss and the two outgoing cross equations for $\bar Q,\bar Y$. Their sources are algebraic in the known cone fields and their angular derivatives through order two and linear in $\bar A$. All $z$ equations in this computation carry $\delta$ at $\tau=0$. The $H_4$ formula uses a $z$ derivative of the prescribed smooth profile. The other curvature components use the algebraic and angular identities above. The fixed profiles have bounded $z$ derivatives, so ordinary differentiability in the dummy parameter $s$, with bounded remainders on $0\le z\le1$, applies to this sequence of ODEs. Their coefficients are those from (12) by formal compatibility. The corner values are the same. No new $\partial_v$ derivative of rough background data enters this comparison.

