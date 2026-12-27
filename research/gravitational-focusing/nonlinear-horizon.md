# Nonlinear matching to an affine Schwarzschild horizon

The following results concern the vacuum null constraint hierarchy through incoming curvature on one outgoing null hypersurface. They extend GF-020–024. In particular, the initial optical quantities in GF-024 can all be prescribed within a precise range. The proof uses compactly supported conformal deformations with vanishing first two affine moments. They change the optical variables at second order and leave the incoming endpoint unchanged at first order.

**Status.** The statements below are proved for the hierarchy. Priority has not been established. The formulas use the conventions of Stefan Czimek, [arXiv:2610.35836v1](https://arxiv.org/abs/2610.35836), Sections 2 and 3, in the affine case. That work is also a source for the idea of rotating the polarization to transport angular momentum. The constructions and proofs here are local to the round Schwarzschild horizon. They use no global existence or stability theorem.

## Notation

Use the unit sphere $(S^2,q)$, the affine interval $[1,2]$, $\gamma=r^2c$, $\det c=\det q$, and $\Omega=1$ as in GF-024. Write $e=\underline\eta$, $N=\underline\chi$, $A=\underline\alpha$ and prime for $\partial_s$. Use $\nabla$ and $d$ for the angular connection of $q$ and the angular differential, respectively. We identify a trace-free symmetric two-tensor with the $q$-self-adjoint trace-free endomorphism obtained by raising its first index. For any endomorphism $H$ use
\[
 (\mathop{\rm Div}H)_A=\nabla_B H^B{}_A.
\]
The Hodge star on one-forms in this note sends $dx^1$ to $dx^2$ in a positively oriented orthonormal coframe. The corresponding rotation of vectors is denoted $J$. Thus $J e_1=e_2$. This fixes signs independently of conventions for the left dual of a tensor. For a trace-free symmetric endomorphism $T$, the product $JT$ is again trace free and symmetric.

Use integer $m\ge6$. Fields built into the conformal metric have angular regularity $H^m$. Dependence on $s$ of a freely chosen conformal profile can be taken $C^j([1,2];H^m)$ for any $j\ge1$. All Sobolev spaces refer to $q$. Constants and the smallness threshold may depend on the fixed profiles and their norms.

## GF-025. Second-order optical map

Let $c=q\exp(\delta K)$ with $K$ trace-free symmetric, and fix $r(2)=1$, $r'(2)=0$, $e(2)=0$. Define
\[
 \begin{aligned}
 E(K)&=\tfrac18\int_1^2\operatorname{tr}(K'^2)\,ds,\\
 W(K)&=\tfrac18\int_1^2(s-1)\operatorname{tr}(K'^2)\,ds,\\
 Q(K)&=-\tfrac14\int_1^2\Big(
       \mathop{\rm Div}[K,K']+\operatorname{tr}(K'\nabla K)\Big)\,ds .
 \end{aligned} \tag{25.1}
\]
Here $[K,K']=KK'-K'K$ and the trace in the last integrand is a one-form. These expressions are pointwise in the angle. Then
\[
 \begin{aligned}
 r'(1)&=\delta^2 E(K)+O(\delta^3),&
 1-r(1)&=\delta^2 W(K)+O(\delta^3),\\
 e(1)&=\tfrac{\delta}{2}\mathop{\rm Div}(K(2)-K(1))
               +\delta^2\big(Q(K)-dW(K)\big)+O(\delta^3).
 \end{aligned} \tag{25.2}
\]
The remainders hold in $H^m$ for $r,r'$ and $H^{m-1}$ for $e$, smoothly in bounded neighborhoods of $K$. Quadratic expressions in (25.1) are additive over disjoint affine supports.

**Proof.** The exact affine equations from GF-024 and the torsion equation in Czimek, Section 3, give
\[
 \begin{aligned}
 r''&=-\tfrac18\operatorname{tr}\big((c^{-1}c')^2\big)r,\\
 r(1)^2e(1)&=\int_1^2
 \left(\tfrac12\operatorname{div}_c(r^2c')-r\,d r'+r'\,dr\right)\,ds .
 \end{aligned} \tag{25.3}
\]
Here $\operatorname{div}_c$ acts on a covariant two-tensor. The Volterra formula in GF-024 gives the first line of (25.2). Integration of the last two terms in (25.3) gives $-\delta^2 dW(K)+O(\delta^3)$.

For any symmetric tensor $H$, equal volume forms of $q,c$ imply
\[
 (\operatorname{div}_c H)_A=
   \nabla_B(c^{BC}H_{CA})-\tfrac12
       \operatorname{tr}\big((c^{-1}H)c^{-1}\nabla_A c\big).
 \tag{25.4}
\]
In fact the contracted connection difference on the index $B$ vanishes. On the other index of $c^{-1}H$, two of the three connection terms cancel by symmetry, leaving the trace displayed. Put $H=r^2 c'$. We have
\[
 c^{-1}c'=\delta K'-\tfrac12\delta^2[K,K']+O(\delta^3),\qquad
 c^{-1}\nabla c=\delta\nabla K+O(\delta^2).
\]
Since $r=1+O(\delta^2)$, substitution into (25.4) and (25.3) gives (25.2). Sobolev algebra estimates and smooth ODE dependence justify the expansions. For example, if a smooth Banach-valued expression $G(\delta,p)$ has $G(0,p)=\partial_\delta G(0,p)=0$ identically in the parameters $p$, division by $\delta^2$ extends smoothly by
$\int_0^1(1-t)\partial_\delta^2 G(t\delta,p)\,dt$.

## GF-026. Moment-free angular control

For an open interval $I\Subset(1,2)$ and a prescribed one-form $Z\in H^{m-1}$, there exist smooth radial profiles supported in $I$ and a family of trace-free symmetric controls $P=P(f,g)\in C_s^\infty H^m$ with
\[
 \int_1^2 P\,ds=\int_1^2(2-s)P\,ds=0 .
\]
Here $f,g\in H^m$ have zero mean. The family is smooth near some $(f_*,g_*)$ and satisfies
\[
 Q(P(f_*,g_*))=Z,\qquad
 D_{f,g}Q(P)(\dot f,\dot g)=*d\dot f-\tfrac12d\dot g .
 \tag{26.1}
\]
This differential is a bounded isomorphism onto $H^{m-1}$ one-forms. At the solution one may make $\|E(P)\|_{C^0}+\|W(P)\|_{C^0}$ arbitrarily small. No claim of smallness in high angular derivatives of the controls is intended.

**Proof.** Construct a global finite family $T_i$ by taking an orthonormal basis of the Euclidean symmetric $3$-by-$3$ matrices for the trace inner product, restricting each bilinear form to tangent planes of the unit sphere, and taking its trace-free part. These are the projections of an orthonormal basis onto the rank-two bundle in question, so
\[
 \sum_i |T_i|^2=2,\qquad
 \sum_i\operatorname{tr}(JT_i\nabla T_i)=0. \tag{26.2}
\]
For the second identity the sum is independent of the ambient orthonormal basis, hence invariant under every rotation. A rotation-invariant one-form on $S^2$ vanishes. For any smooth angular phase $\theta$, the fields
\[
 T_i^\theta=(\cos\theta)T_i+(\sin\theta)JT_i
\]
still satisfy the first identity, and the second sum now equals $2d\theta$. This follows from $\nabla J=0$.

For each $i$ use a separate real bump $h_i$ supported in $I$, with all supports disjoint. Take $h_i$ proportional to the second derivative of a nonzero compactly supported smooth bump and normalize $\int(h_i')^2ds=1$. Thus $h_i$ and $h_i'$ both have zero moments against $1,s$. Each new group below uses fresh disjoint supports. Write
\[
 P_\theta(a,b,c)=\sum_i
  \big[h_i\,a T_i^\theta+h_i'(b\,JT_i^\theta+c\,T_i^\theta)\big]
\]
for scalar angular coefficients $a,b,c$. Then exactly
\[
 Q(P_\theta(a,b,c))
     =*d(ab)+ab\,d\theta+\tfrac12(c\,da-a\,dc).
 \tag{26.3}
\]
Indeed, for a single profile $hT+h'U$ one has
$\int h h''=-1$ and $\int h'h'=1$. Formula (25.1) reduces to
\[
 Q(hT+h'U)=\tfrac12\mathop{\rm Div}[T,U]
        +\tfrac14\operatorname{tr}(U\nabla T-T\nabla U).
\]
Now $[T,JT]=-|T|^2J$ and $\mathop{\rm Div}(vJ)=-*dv$. In the second term the contributions containing $da$ or $db$ from the rotated direction drop out by orthogonality of $T$ and $JT$. Applying (26.2) with phase gives (26.3).

Fix a small positive constant $a_0$. A group with $\theta=0$ and $(a,b,c)=(a_0,f/a_0,g/a_0)$ produces $*df-\tfrac12dg$ exactly. The Hodge theorem here can be seen directly by taking the divergence and the scalar curl, solving the mean-free scalar Laplace equations, and using the absence of harmonic one-forms on $S^2$. Thus the map of $(f,g)$ is an isomorphism from mean-free $H^m\times H^m$ to $H^{m-1}$ one-forms.

To handle arbitrary $Z$ at small optical cost, approximate it in $H^{m-1}$ by a smooth $Z_0$. Write $\phi_j=x_j|_{S^2}$ for the three ambient Cartesian coordinates. Then $Z_0=\sum_{j=1}^3 z_jd\phi_j$ where $z_j=Z_0(\nabla\phi_j)$, since $\sum_jd\phi_j\otimes d\phi_j=q$. For each $j$ use two groups with
\[
 \theta=\pm n\phi_j,\qquad
 (a,b,c)=(a_0,\ \pm z_j/(2na_0),\ 0).
\]
The $*d(ab)$ terms cancel and the remaining contributions sum to $Z_0$. Take $f_*,g_*$ as the Hodge solution for $Z-Z_0$ in the zero-phase group.

For each profile $hT+h'U$ its unweighted energy is
\[
 E(hT+h'U)=\tfrac18(|T|^2+\|h''\|_{L_s^2}^2|U|^2)
\]
since $\int h'h''=0$. Also $0\le W\le E$. With the seven groups fixed, first take $a_0$ small. Then take the approximation close enough for $f_*/a_0,g_*/a_0$ to be small in $C^0$ by Sobolev embedding. Finally take $n$ large enough for all $z_j/(na_0)$ to be small. The angular phases do not enter the energy bound. This proves the claim.

**Regularity point.** Multiplying a nonsmooth $H^{m-1}$ one-form directly into a conformal metric of class $H^m$ would lose a derivative. Only a smooth approximation is used in the rapidly varying phases. The Hodge inverse gains the derivative required for the remaining control.

## GF-027. Independent radius and expansion controls

Fix $1<a<b<2$. In any two small disjoint symmetric neighborhoods of $a$ and $b$, one can build moment-free profiles $P_a(u),P_b(v)$ with
\[
 \begin{array}{lll}
 E(P_a)=u,&W(P_a)=(a-1)u,&Q(P_a)=0,\\
 E(P_b)=v,&W(P_b)=(b-1)v,&Q(P_b)=0
 \end{array} \tag{27.1}
\]
for arbitrary strictly positive $u,v\in H^m$. The dependence on $u,v$ is smooth.

**Proof.** For each $i$ choose a bump $h_i$ consisting of two reflected copies about $a$ of a second derivative as above. Use pairwise disjoint supports and normalize $\int(h_i')^2=1$. Then $\int(s-1)(h_i')^2=a-1$. Take
$P_a(u)=\sum_i 2\sqrt u\,h_i T_i$. The frame sum (26.2) gives the first line. A single scalar radial profile times a fixed angular tensor has $Q=0$ by $\int h_i h_i'=0$. Repeat about $b$. Smoothness of the square root follows from strict positivity on the compact sphere.


## GF-028. Exact two-ended matching with fixed generator and angular labels

**Statement.** On the unit sphere fix $C(s)$ trace-free symmetric in $C_s^jH^m$, vanishing in a final collar, $D\in H^{m-2}$ symmetric, $B\in H^{m-4}$ trace free symmetric, $E,W\in H^m$ scalars and $Z\in H^{m-1}$ a one-form. At $s=1$ prescribe
\[
 \begin{aligned}
 c&=q\exp(\delta C(s))\quad\text{on an initial collar},\\
 r(1)&=1-\delta^2 W,&r'(1)&=\delta^2 E,\\
 e(1)&=-\tfrac\delta2\mathop{\rm Div} C(1)+\delta^2 Z,\\
 N(1)&=-q+\delta D,&
 A(1)&=\delta\,{\rm TF}_{c(1)} B .
 \end{aligned} \tag{28.1}
\]
The trace-free projection is an isomorphism from the $q$ trace-free bundle onto the $c(1)$ trace-free bundle for small $\delta$. Thus the last prescription allows all nearby incoming curvature tensors with the appropriate trace condition.

Here is a sufficient condition on the inputs. Fix a trial first-order conformal profile $K_*\in C_s^jH^m$ equal to $C$ in the initial collar, zero in a final collar, and a target cut variation $F_*\in H^m$. Require the following.

1. With $\gamma$ varied by $K_*$, incoming initial variations $D,B$, and final torsion zero, the incoming endpoint agrees to first order with the Schwarzschild target at $s=2+\delta F_*$. This is a linear test via GF-020–022. In particular, one can always arrange this first condition by adding two compact moment profiles to $C$ and solving for their coefficients and $F_*$.
2. Choose $1<a<b<2$ so that $K_*$ vanishes in small open neighborhoods of $a,b$. There is also some unused open interval in the interior where it vanishes, disjoint from those two neighborhoods. It suffices to shrink a neighborhood to leave a spare interval. All control intervals are disjoint from the prescribed initial and final collars.
3. With $E_*=E(K_*)$, $W_*=W(K_*)$, one has everywhere
\[
 (a-1)(E-E_*)<W-W_*<(b-1)(E-E_*).
 \tag{28.2}
\]
In particular $E-E_*>0$. This is a strict pointwise condition. There is no further smallness assumption on $Z$.

Then for every sufficiently small $\delta>0$ there is a solution of the full affine hierarchy through $A$, with initial data (28.1), agreeing on the final collar with the unit Schwarzschild horizon after the cut change $s\mapsto s+\delta F_\delta(x)$. Here $F_\delta\to F_*$ in $H^m$. All fields differ from their background values by $O(\delta)$ in the derivative hierarchy of GF-024. The outgoing expansion is everywhere nonnegative and vanishes on the final collar. The solution is smooth for smooth inputs. The existence conclusion holds in a neighborhood of the fixed scaled inputs with a common positive upper bound for $\delta$.

**Proof.** Choose compact smooth radial functions $p_0,p_1$ with moment vectors $(1,0),(0,1)$ against $1,2-s$, supported away from the prescribed collars. They may overlap the trial profile. Such functions exist in any interior interval of positive length, by taking two normalized bumps with different centers and inverting the moment matrix. Use unknowns $M_0,M_1\in H^m_{\rm STF}$ and $F\in H^m$. Set
\[
 \begin{aligned}
 K&=K_*+p_0 M_0+p_1 M_1+P(f,g)+P_a(u)+P_b(v),\\
 c&=q\exp(\delta K).
 \end{aligned} \tag{28.3}
\]
Use GF-026 in the unused interval for
$Z+dW-Q(K_*)$. The controls in GF-027 are supported about $a,b$. Their supports and the support of $P$ are pairwise disjoint, and disjoint from $K_*$. The moments of all three controls vanish. No disjointness from $p_0,p_1$ is required, since their coefficients will be zero at the base point.

Solve the optics and torsion **backward** from $(r,r',e)(2)=(1,0,0)$, then solve $N,A$ **forward** from (28.1). These are the smooth Banach space ODE maps described in GF-024. The first residual is the difference of $(N,A)(2)$ from the target in GF-021 with cut $\delta F$, divided by $\delta$. The optical residuals are
\[
 \begin{aligned}
 R_E&=r'(1)/\delta^2-E,&
 R_W&=(1-r(1))/\delta^2-W,\\
 R_Z&=\big(e(1)+\tfrac\delta2\mathop{\rm Div}C(1)\big)/\delta^2-Z+dR_W .
 \end{aligned} \tag{28.4}
\]
They extend smoothly to $\delta=0$ by GF-025. At zero the last residual is simply $Q(K)-Z-dW$.

At $\delta=0$ take $M_0=M_1=0$ and $F=F_*$. The first residual vanishes by the linear test and the two vanishing moments of the other controls. The difference of two first-order profiles with fixed endpoints is compactly supported for these variations, so GF-020–022 apply directly to this difference. The first residual is independent of $f,g,u,v$ at $\delta=0$. Next take $(f_*,g_*)$ from GF-026. By the support conditions and (27.1), $R_Z=0$ independently of $u,v$. Write $E_P,W_P$ for the energy and weighted energy of this choice. Finally solve
\[
 u+v=E-E_*-E_P,\qquad
 (a-1)u+(b-1)v=W-W_*-W_P .
 \tag{28.5}
\]
The positive uniform margins in (28.2) permit $E_P,W_P$ small enough in $C^0$ for both solutions to be strictly positive. They belong to $H^m$.

The derivative of the residual in the order
\[
 (M_0,M_1,F),\quad (f,g),\quad (u,v)
\]
is block lower triangular at this solution. Its first diagonal block is the isomorphism GF-022 with cut sign reversed, its second is the Hodge isomorphism (26.1), and its third is the constant matrix in (28.5), of determinant $b-a$. All off-diagonal blocks are bounded by GF-024–027. Thus the derivative is a Banach space isomorphism with the incoming spaces of GF-022, followed by $H^{m-1}$ one-forms and two $H^m$ scalars. The implicit function theorem proves exact matching for small $\delta$.

To see openness in the scaled data, variation of a prescribed collar profile $C$ can be added to $K_*$ with a fixed radial cutoff equal to one on the prescribed collar and zero before the other controls. All other inputs enter the residual smoothly. The same implicit function theorem applies with these extra parameters. On a final collar $\chi=0$, $e=0$, and agreement of $N,A$ follows by backwards uniqueness as in GF-024. The sign $r'\ge0$ follows from the exact concavity equation with $r>0$ and $r'(2)=0$. In particular, there is no violation of GF-023.

For smooth data, smoothness in the angle can be checked without assuming a single smallness threshold works in all Sobolev norms. Include the finitely many fixed angular profiles used in the construction as auxiliary parameters, together with the data, in the residual. Rotate all of them by the same element of $SO(3)$, using the natural action on tensor fields. Their orbits are smooth into the fixed Banach spaces when the profiles are smooth. The equations commute with rotations. The rotated unknowns therefore solve the equations for the rotated parameters, and are in the uniqueness neighborhood for small rotations by strong continuity of rotations in Sobolev spaces. They coincide with the smooth implicit solution. One can use this argument at each small fixed positive $\delta$, where the unscaled residual is smooth as a function of the auxiliary profiles and its derivative in the unknowns is invertible. All iterated Lie derivatives along infinitesimal rotations are thus in the given Sobolev spaces. These vector fields span the tangent spaces, which gives smoothness in the angle. Smoothness in $s$ follows by differentiating the ODEs.

**Example.** If $C=D=B=0$, take $K_*=0$, $F_*=0$. For every strictly positive $E\in H^m$ and $0<W<E$ everywhere one can choose $a,b$ such that (28.2) holds, using compactness. Then *any* $Z\in H^{m-1}$ is allowed at order $\delta^2$. This includes exactly round initial angular metrics, zero torsion, strictly positive outgoing expansion and exactly Schwarzschild incoming values $N(1)=-q$, $A(1)=0$. For a round initial angular metric in this example take $W$ constant. The theorem also allows small scaled changes of $C,D,B$ about this example.

**Scope.** This is a constraint-level statement, with the gauge fixed and the initial torsion's first-order term determined by the initial conformal metric. The angular cost of realizing a large $Z$ may force $\delta$ very small. In particular the construction supplies no uniform estimate as the prescribed scaled fields themselves grow. It does not control additional transverse derivatives beyond the hierarchy through $A$.


## GF-029. Allowing an angular boost and a change of generator labels

The restrictions on the first-order torsion and the radius in GF-028 can be reduced. For unit target radius the leading restrictions are a vanishing *mean* radius variation and vanishing *rotational* torsion at first order. The second-order budget for the radius is now just one scalar inequality on each side.

**Data.** Use $\langle h\rangle=(4\pi)^{-1}\int_{S^2}h\,d\mu_q$, and let $\mathcal K$ be the three-dimensional space of one-forms dual to rotational Killing fields of $q$. Denote its $L^2(q)$ projection by $\Pi_{\mathcal K}$. Prescribe the initial conformal collar, incoming $N,A$ and $r'(1)=\delta^2 E$ as in GF-028. Replace $r(1),e(1)$ by
\[
 \begin{aligned}
 r(1)&=\sqrt{1-\delta^2(2w+\langle R^2\rangle)}+\delta R,
     &R&\in H^m,\quad\langle R\rangle=0,\quad w\in\mathbb R,\\
 e(1)&=\delta z+\delta^2 \ell,
     &z&\in H^{m-1}\cap\mathcal K^\perp,\quad\ell\in\mathcal K .
 \end{aligned} \tag{29.1}
\]
Thus the initial area divided by $4\pi$ is exactly $1-2\delta^2 w$.

**Gauge and first-order test.** In the target use generator labels
$\Psi_\delta(x)=\exp_x^q(\delta X(x))$, and Schwarzschild affine parameter
\[
 S(s,x)=e^{\delta b_0(x)}s+\delta F(x).
\]
Here the vector field $X\in H^{m+1}$ is perpendicular to the rotations and $b_0,F\in H^m$, with $\langle b_0\rangle=0$. For small $\delta$, $\Psi_\delta$ is a diffeomorphism since it is $C^1$ close to the identity and has degree one. Write
\[
 \Gamma=\Psi_\delta^*q,\qquad
 \rho^2=d\mu_\Gamma/d\mu_q,\qquad
 C_2(X,\delta)=\delta^{-1}\log\big(q^{-1}\rho^{-2}\Gamma\big).
\]
These are smooth maps into $H^m$ including at $\delta=0$, where $C_2(X,0)=\mathcal D X^\flat$. In fact $\delta^{-1}(\Gamma-q)$ tends to the Lie derivative of $q$, $\delta^{-1}(\rho-1)$ tends to $\tfrac12\operatorname{div}X$, and all operations are smooth functions of $x,X,\nabla X$ near the identity. There is no composition of two unknown fields of finite Sobolev regularity.

Solve the linear system
\[
 \tfrac12\operatorname{div}X_*=R,\qquad
 db_{0*}+\tfrac12\mathop{\rm Div}
       (\mathcal D X_*^\flat-C(1))=z .
 \tag{29.2}
\]
Here and below $\mathcal D$ on one-forms is as in GF-020. This system always has a unique solution in the chosen gauge. Choose a trial $K_*$ equal to $C$ in the initial collar and to $\mathcal D X_*^\flat$ in the final collar. Require that the incoming residual vanish at first order for $X_*,b_{0*},K_*$ and some $F_*$. This is again a linear test, now using the target in (29.4) below. It can always be satisfied by two compact moment corrections and choice of $F_*$ as in GF-028.

Use $E_*,W_*$ and unused intervals about $a,b$ and for torsion as in GF-028. The strict conditions here are
\[
 \begin{aligned}
 E-E_*&>0\quad\text{everywhere},\\
 (a-1)\langle E-E_*\rangle
   &<w-\langle W_*\rangle<(b-1)\langle E-E_*\rangle .
 \end{aligned} \tag{29.3}
\]
There is no further smallness assumption on $\ell$.

**Conclusion.** Under these conditions the exact hierarchy admits the initial data (29.1) and a final Schwarzschild collar with the gauge above for all sufficiently small $\delta>0$. The unknowns $X,b_0,F$ tend to $X_*,b_{0*},F_*$. The regularity, sign of the outgoing expansion, estimates and openness in scaled data are as in GF-028.

**Proof.** In the target the fields are
\[
 \begin{aligned}
 \gamma&=\Gamma,\quad \chi=0,\quad e=\delta\,db_0,\\
 N&=e^{-\delta b_0}(-S\Gamma+2\nabla^2_\Gamma S),\\
 A&=-6e^{-2\delta b_0}(dS\widehat\otimes_\Gamma dS).
 \end{aligned} \tag{29.4}
\]
These follow from the cut formulas GF-021, a pullback by $\Psi_\delta$ and a boost $L\mapsto e^{\delta b_0}L$. The conjugate normal is scaled by $e^{-\delta b_0}$ and the derivative of the boost adds $\delta db_0$ to $e$. Each target field is smooth in the indicated spaces, using $\nabla_\Gamma^2 S\in H^{m-2}$. In particular the target is affine along each generator.

The map in (29.2) is an isomorphism after the indicated projections. To see this, write $X^\flat=dp+*dh$ with mean-free $p,h$. Excluding rotations removes the $\ell_{\rm sph}=1$ part of $h$, where $\ell_{\rm sph}$ is the scalar harmonic degree. The divergence fixes $p\in H^{m+2}$. The coexact part of $\mathop{\rm Div}\mathcal D X^\flat$ is $*d(\Delta+2)h$, determining $h\in H^{m+2}$ from the coexact data perpendicular to $\mathcal K$. The exact equation then fixes the mean-free $b_0\in H^m$. All inversions are bounded by the spherical harmonic estimates of GF-022. The divergence of a symmetric tensor is perpendicular to every Killing field by integration by parts, so the right-hand side of the projected equation indeed gives (29.2).

Take the conformal profile (28.3) and add
\[
 \tau_2(s)\big(C_2(X,\delta)-C_2(X_*,0)\big)
\]
with $\tau_2$ zero on the initial collar and one on the final collar. Let $r(2)=\rho$, $r'(2)=0$, $e(2)=\delta db_0$. Solve backwards for the optics and torsion, then forwards for the incoming fields as before. The incoming curvature residual is projected onto the $q$ trace-free bundle, an isomorphism on the $\Gamma$ trace-free bundle for small $\delta$. Divide the incoming residual by $\delta$.

For the remaining equations take the residuals of
\[
 \begin{aligned}
 \frac{r(1)-\langle r(1)\rangle}{\delta}&=R,&
 \frac{(I-\Pi_{\mathcal K})e(1)}{\delta}&=z,\\
 \frac{\Pi_{\mathcal K}e(1)}{\delta^2}&=\ell,&
 \frac{r'(1)}{\delta^2}&=E,&
 \frac{1-\langle r(1)^2\rangle}{2\delta^2}&=w .
 \end{aligned} \tag{29.5}
\]
For $\delta>0$ these are equivalent to the initial conditions since $r(1)$ is positive and near one. We verify that all residuals extend smoothly to zero and identify their limits. Let $K_0$ denote the total conformal profile at $\delta=0$ and let $\rho_1=\tfrac12\operatorname{div}X$. Then
\[
 \begin{aligned}
 r(1)&=\rho-\delta^2 W(K_0)+O(\delta^3),&
 r'(1)&=\delta^2 E(K_0)+O(\delta^3).
 \end{aligned}
\]
In particular $\langle\rho^2\rangle=1$ exactly by change of variables, so the last left-hand side of (29.5) tends to $\langle W(K_0)\rangle$. The first line of (29.5) tends to the left-hand side of (29.2).

For completeness the rotational torsion limit is
\[
 \lim_{\delta\to0}\frac{\Pi_{\mathcal K}e(1)}{\delta^2}
   =\Pi_{\mathcal K}\left[Q(K_0)
        +(\nabla_B\rho_1)(K_0(2)-K_0(1))^B{}_{\cdot}\right].
 \tag{29.6}
\]
To check this, add $\rho^2\delta db_0$ to the right side of (25.3). In $r^2 c^{-1}c'$ the factor $r^2=1+2\delta\rho_1+O(\delta^2)$ contributes at second order
$\mathop{\rm Div}(\rho_1(K_0(2)-K_0(1)))$ after integration and the factor $1/2$. Division by $r(1)^2$ cancels the term with the undifferentiated $\rho_1$ and the boost factor. The remaining term is the contraction in (29.6). The contribution $-dW$ is perpendicular to rotations. The $\delta$-variation of $K$ contributes a divergence of a symmetric tensor from the endpoints, also perpendicular to rotations. All first-order terms are gradients or divergences of symmetric tensors, so the division by $\delta^2$ is smooth. This proves (29.6).

At zero use $X_*,b_{0*},F_*$, $M_0=M_1=0$. For the torsion equation, take the smooth one-form
\[
 Z_0=\ell-\Pi_{\mathcal K}\left[Q(K_*)
       +(\nabla_B R)(K_*(2)-K_*(1))^B{}_{\cdot}\right]\in\mathcal K.
\]
Use the six high-phase groups of GF-026 to produce it exactly at arbitrarily small $C^0$ optical cost. In the seventh group take $g=0$ and let $f$ range over scalar harmonics of degree one, based at $f=0$. The differential $*df$ is an isomorphism onto $\mathcal K$. These groups have zero moments, so the incoming residual at zero is unaffected. They are disjoint from $K_*$, and the two energy controls have zero $Q$. Thus (29.6) holds with precisely the required value.

Put $H=E-E_*>0$. Use the energy controls $P_a(u),P_b(vH)$, where $v$ is now a real scalar. With $E_P,W_P$ from the torsion controls, solve
\[
 \begin{aligned}
 u+vH&=H-E_P,\\
 (a-1)\langle u\rangle+(b-1)v\langle H\rangle
    &=w-\langle W_*\rangle-\langle W_P\rangle .
 \end{aligned}
\]
The scalar denominator after substitution is $(b-a)\langle H\rangle>0$. At $E_P=W_P=0$, (29.3) gives $0<v<1$ and $u=(1-v)H>0$. These inequalities persist for sufficiently small optical cost. The linear map in these equations is a bounded isomorphism from $H^m\times\mathbb R$ to itself.

The derivative of the full extended residual is block lower triangular in the order
\[
 (X,b_0),\quad(M_0,M_1,F),\quad f,\quad (u,v).
\]
The respective diagonal blocks are the isomorphism of (29.2), GF-022 with cut sign reversed, $*d$ on degree one, and the last energy system. The first two rows are independent of the moment-free controls at zero. The rotational row is independent of $u,v$ there by the disjoint support construction. This proves invertibility. Apply the implicit function theorem, collar uniqueness and the regularity argument of GF-028 to conclude.

**Open family.** For example, fix any $E>0$ in $H^m$, $0<w<\langle E\rangle$ and any $\ell\in\mathcal K$. At $R=z=C=D=B=0$ take $X_*=b_{0*}=F_*=K_*=0$, with $a,b$ straddling $1+w/\langle E\rangle$. Conditions (29.3) hold. Thus the theorem also handles independent sufficiently small scaled $R,z,C,D,B$ and small variations of $E,w,\ell$ about these values. In this example the initial metric and nonrotational torsion can have order $\delta$ changes, the positive outward derivative and the area deficit have order $\delta^2$ and the rotational torsion can be any fixed multiple of $\delta^2$.

