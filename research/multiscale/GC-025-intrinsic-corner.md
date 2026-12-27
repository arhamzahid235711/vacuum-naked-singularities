# GC-025. Intrinsic axial corner and complete bounded-ratio vacuum wedge without SR

**Result and scope.** For every prescribed finite order there is a family of nonzero axial round four-tuples with \(W_0=1\), together with the geometric torsion, expansion, stationary and terminal-zero outgoing shears and actual characteristic data satisfying GC-010 and GC-018. They give a bounded-ratio exterior including the full larger punctured spatial face and relative collars needed by MS. This argument uses neither the SR interior theorem nor RSR's tuple solver, frozen-shear theorem or exterior existence theorem. The local existence and estimates used after the data construction are precisely GC-018, GC-010 and GC-016e with their stated inputs. The numerical corner coefficients are the geometric ones verified in GC-010a and GC-022b. The assertions here do **not** assume or conclude that a matching regular-vertex cap exists. In particular the limiting shear and interior scaling issues are distinct. The auxiliary results below spell out what the corner contributes to such an argument.

## GC-025a. Solving the scalar constraint on the round sphere

Take \(g_0=q\), the fixed unit round metric, and \(W_0=1\). Choose first the finite order required below, with a reserve. Choose a small fixed \(\gamma>0\) and the smooth \(0\le a(\theta)\le1\) of GC-017a, symmetric about \(\pi/2\), nondecreasing on the northern hemisphere, zero on \([0,\gamma]\), one on \([2\gamma,\pi/2]\) and reflected. The derivative bounds are \(O_j(\gamma^{-j})\). Define
\[
 t=-\cos\theta,\qquad w=1-t^2,\qquad
 q=dt^2/w+w\,d\phi^2,\qquad
 J=\partial_\phi,\qquad
 \beta(t)=\int_0^t\frac{a(\theta(s))}{1-s^2}\,ds .
\]
Write \(a(t)\) for \(a(\theta(t))\) below. These functions are smooth on \([-1,1]\) because the cutoff vanishes near the endpoints. We seek
\[
          B=p(t)\partial_t+\epsilon\beta(t)J,\qquad
          D=\operatorname{div}_q B=p',\qquad p(-1)=p(1)=0.
\]
Here \(\epsilon>0\) is chosen after every order and fixed cutoff. The first field extends over the poles as \((p/w)\nabla_q t\); \(J\) is a smooth Killing field. In the orthonormal coframe \(dt/\sqrt w,\sqrt w\,d\phi\), the trace-free deformation \(S_q B=\mathcal L_B q-Dq\) has matrix
\[
        \begin{pmatrix} X & \epsilon a\\ \epsilon a&-X\end{pmatrix},
        \qquad X=D+2tp/w .
\]
Indeed \((\mathcal L_B q)_{t\phi}=w\epsilon\beta'=\epsilon a\), and the diagonal entries of \(\mathcal L_Bq\) in the coframe are \(2D+2tp/w\), \(-2tp/w\). Thus the incoming Raychaudhuri constraint, GC-017 (3) with \(2P_0=\kappa\), is
\[
 (1-p\partial_t)D=\tfrac12(D^2+X^2+\epsilon^2a^2)+\kappa(2D-4).
                                                               \tag{1}
\]
The endpoint values are included by continuity. One must solve simultaneously for the constant and the field. We give a direct contraction with finite derivative reserve.

Use the average \(\langle f\rangle=\tfrac12\int_{-1}^1 f\,dt\). Fix an integer \(k\ge3\). On the closed ball of even mean-zero \(D\) of radius \(R\epsilon^2\) in \(C^{k,1}([-1,1])\) use the \(C^k\) distance. This metric space is complete because the Lipschitz bound on the last derivative passes to uniform limits. Set \(p(t)=\int_{-1}^tD\), so \(p\) is odd and vanishes at the endpoints. The linear map \(D\mapsto p/w\) is bounded in \(C^k\) and in \(C^{k,1}\). For \(t\ge0\) use
\[
 \frac{p(t)}{1-t}=-\int_0^1D(t+s(1-t))\,ds
\]
and divide by \(1+t\); on the other half use the lower endpoint. Also \(\|p\|_{C^{k+1,1}}\lesssim_k\|D\|_{C^{k,1}}\).

Let \(\Phi_s\) solve \(\dot t=p(t)\) for positive time and put
\[
       L_pF=\int_0^\infty e^{-s}F\circ\Phi_s\,ds .
\]
The flow is global on the closed interval with fixed endpoints. For either indicated norm \(Y=C^k,C^{k,1}\), composition satisfies
\[
          \|F\circ\Phi_s\|_Y\le C_k
                     e^{C_k\|p\|_{C^{k+1,1}}s}\|F\|_Y .
\]
For example differentiate the transport equation \(\partial_s h=p\partial_t h\). Along the negative flow, each derivative through order \(k\) solves a triangular system with coefficients bounded by \(C_k\|p\|_{C^{k+1}}\). Difference quotients at order \(k\) are controlled by comparing two such trajectories; their separation changes by at most the factor \(e^{\|p'\|_\infty s}\) and coefficient differences cost their separation times \(C_k\|p\|_{C^{k+1}}\). Equivalently use the order \(k+1\) bound after smooth approximation with bounded last derivative, and pass to the limit. Thus \(L_p\) is uniformly bounded in both norms on the ball for small \(\epsilon\), and \(L_p1=1\). Integration by parts gives \((1-p\partial_t)L_pF=F\). A bounded \(C^1\) homogeneous solution would grow like \(e^s\) along a trajectory unless zero, giving uniqueness. For two inputs the resolvent identity gives
\[
 \|(L_p-L_{\tilde p})F\|_{C^k}
   \le C_k\|(p-\tilde p)\partial_t L_{\tilde p}F\|_{C^k}
\]
when \(F\) is smooth enough. In the stated \(C^{k,1}\) class use the corresponding difference bound
\[
 \|(L_p-L_{\tilde p})F\|_{C^k}
     \le C_k\|p-\tilde p\|_{C^k}\|F\|_{C^{k,1}} .               \tag{2}
\]
To justify this last inequality, approximate \(F\) by smooth functions converging in \(C^k\) with uniformly bounded \(C^{k+1}\) norm. For those functions apply the resolvent identity and the \(C^{k+1}\) bound, and then use boundedness on \(C^k\). No derivative of a merely Lipschitz function is assumed continuous.

For the input \(D\) let \(G=(D^2+X^2+\epsilon^2 a^2)/2,\ H=2D-4\), and set
\[
 \kappa[D]=-\frac{\langle L_p G\rangle}{\langle L_p H\rangle},
 \qquad {\cal T}D=L_pG+\kappa[D] L_p H .
\]
These functions are even, the output has zero mean, and the denominator is \(-4+O(R\epsilon^2)\). The numerator is positive since \(G\ge0\) is positive on the central band; the inverse is a positive integral. In the high norm,
\[
 \|\mathcal TD\|_{C^{k,1}}+|\kappa[D]|
       \le C_{k,\gamma}\epsilon^2 + C_k R^2\epsilon^4 .
\]
Choose \(R\) sufficiently large, then \(\epsilon\) sufficiently small. This preserves the ball. For differences the variation of \(G\) costs \(C_R\epsilon^2\|\delta D\|_{C^k}\); its inverse variation by (2) is of the same size. The variation of \(L_p H\) costs \(C_R\|\delta D\|_{C^k}\) and occurs multiplied by \(\kappa[D]\) or the numerator of the quotient. Consequently
\[
    \|\delta{\cal T}D\|_{C^k}+|\delta\kappa[D]|
       \le C_{k,\gamma,R}\epsilon^2\|\delta D\|_{C^k}.
\]
This proves contraction for small amplitude and supplies an exact solution of (1) with the required finite differentiability. The argument holds at every preassigned finite order, with no assertion that any fixed amplitude gives all differentiability orders.

Put \(\mathcal A=\int_{-1}^1a^2\,dt=2-O(\gamma^2)\). The equation and the bound \(D,p/w=O_\gamma(\epsilon^2)\) give, with one derivative in reserve,
\[
 \kappa=\epsilon^2\mathcal A/16+O_\gamma(\epsilon^4),\qquad
 D=\tfrac12\epsilon^2(a^2-\mathcal A/2)+O_\gamma(\epsilon^4).      \tag{3}
\]
Indeed \(pD'=O_\gamma(\epsilon^4)\) and \(\langle D\rangle=0\). As a check, integrating (1) exactly gives
\(8\kappa=\int_{-1}^1(|S_qB|^2/4-D^2/2)\,dt\).
At either endpoint \(X=0\), and (1) gives \((D-2)(D+4\kappa)=0\), hence \(D=-4\kappa\). In particular \(0<\kappa<1/2\) and \(P_0=\kappa/2\). Writing \(f'(t)=p/w\) and fixing the additive constant by zero mean gives a genuine smooth-to-the-chosen-order meridional gradient. Thus \(B=\epsilon\beta J+\nabla_q f\), with the prescribed **smooth** divergence-free seed exactly and \(f=O_\gamma(\epsilon^2)\). The four-tuple satisfies RSR lines 1511–55 literally, even with \(r=0,\ z_{\rm RSR}=0\) in the seed formula and no angular change of chart. Take \(k\) above the relevant orders and \(\epsilon\) small after the fixed \(\gamma,\delta\) to satisfy the hierarchy and absorb all \(\gamma\)-dependent constants into \(\epsilon^{2-\delta}\). Every azimuthal derivative in the definition vanishes.

## GC-025b. Torsion, expansion and both shears

Write
\[
       Y_0=-q+\tfrac12\mathcal L_B q,\quad \widehat Y_0=S_qB/2,
       \quad\mu_0=-2+D .
\]
The exact regular transports in GC-010 (2) reduce to
\[
\begin{split}
 (2-\mathcal L_B-D)\eta_0
      &=\operatorname{div}_q\widehat Y_0-\tfrac12 dD,\\
 (1-\mathcal L_B-D+2\kappa) C_0
      &=2-2\operatorname{div}_q\eta_0-2|\eta_0|^2 .
\end{split}                                                    \tag{4}
\]
They are solved in this order. For a scalar or one-form \(F\), the equation \((\sigma-\mathcal L_B-h)Z=F\), for \(\sigma=1,2\), has inverse
\[
 Z=\int_0^\infty e^{-\sigma s}
       \exp\!\left(\int_0^s h\circ\Psi_\rho\,d\rho\right)
                 \Psi_s^*F\,ds ,
\]
where \(\Psi_s\) is the flow of \(B\) on the sphere. On every required \(C^j\), the integrand norm is bounded by \(C_j e^{-(\sigma-C_{j,\gamma}\epsilon)s}\|F\|_{C^j}\), by commuting \(j\) round covariant derivatives with the transport equation as in §a. The one-form Lie derivative contributes \(\nabla B\), so start one order higher. This also proves uniqueness among bounded regular solutions by transporting a homogeneous solution with the integrating factor to positive infinity. All fields are axisymmetric by uniqueness and invariance under rotations about the axis. In particular \(\eta_0=O_\gamma(\epsilon)\), and substituting in the first equation gives
\[
 \eta_0=\tfrac14\operatorname{div}_q S_q B+O_\gamma(\epsilon^2),
 \qquad \operatorname{div}_q\eta_0=O_\gamma(\epsilon^2).
\]
Indeed \(\operatorname{div}_q S_q B=(\Delta_q+1)B^\flat\) with the rough nonpositive Laplacian, and applying divergence gives \((\Delta_q+2)D\). Thus the second equation in (4), applied to \(C_0-2\), gives \(C_0-2=O_\gamma(\epsilon^2)\). In particular the positive corner expansion and both homogeneous transports are solved without an assumed interior.

Use exactly the frozen operator of GC-010 (3):
\[
 \mathcal L_* M=\mathcal L_B M-(S_qB)^C{}_{(A}M_{B)C}
                         -\tfrac12D M-2\kappa M,\qquad
 F_*=\nabla_q\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0
                            -\tfrac14 C_0 S_q B .
\]
Here the first \(\mathcal L_B\) is the ordinary Lie derivative, while \(\mathcal L_*\) includes the zeroth-order terms. In the notation of GC-017c this is \(\mathcal A\), not the integral \(\mathcal A\) of (3) above. We now verify all inputs of the semigroup proof GC-017 (12)–(15), independently of any already given interior shear.

In ordinary polar angle the drift coefficient is \(p/\sin\theta\). Integrating (3) from the nearer endpoint gives
\[
   p/\sin\theta=\frac{\epsilon^2}{2\sin\theta}
      \left(\int_0^\theta a(x)^2\sin x\,dx
                         -\tfrac{\mathcal A}2(1-\cos\theta)\right)
       +O_\gamma(\epsilon^4).
\]
The error has the stated finite derivative reserve since \(p/w\) is bounded by integration and \(p/\sin\theta=\sin\theta\,(p/w)\). By monotonicity of \(a^2\) the leading drift is negative in the northern open hemisphere, positive in the southern one. Indeed the average over a proper northern initial segment is strictly less than that over the whole northern half. The derivative at both poles is \(-\epsilon^2\mathcal A/8+O_\gamma(\epsilon^4)\), and on a fixed equatorial neighborhood the leading drift is \(-\epsilon^2(1-\mathcal A/2)\cot\theta/2\). The sign properties persist, with exact equatorial zero by oddness of \(p\). The derivative divided by \(\epsilon^2\) has arbitrarily small upper bound in that neighborhood by choosing \(\gamma\) small and then \(\epsilon\) small. The transition intervals away from poles and equator have drift bounded below in absolute value by \(c_\gamma\epsilon^2\); each trajectory traverses each at most once.

For any required finite \(J_*\), choose \(\beta_*>0\) with \(J_*\beta_*<1/100\) and use that small upper bound with \(\beta_*/2\). Integrating the drift derivative along the flow gives \(|\partial_\theta\theta_s|\le C_\gamma e^{\beta_*\epsilon^2s/2}\). Trajectories starting near the poles go toward the poles, so \(\sin\theta_s/\sin\theta\) stays bounded. Differentiating \(\phi_s=\phi+\epsilon\int_0^s\beta(\theta_\rho)d\rho\) and absorbing the time integral in the weaker exponent gives
\[
                  \|d\Psi_s\|_\infty
                         \le C_{\epsilon,\gamma} e^{\beta_*\epsilon^2s}.
\]
On the two original covariant tensor slots the operator is \(\nabla_B\) plus the skew action of \(\operatorname{Alt}\nabla B\) plus the scalar \(D/2-2\kappa\). By (3) this scalar is \(\epsilon^2(a^2-\mathcal A)/4+O_\gamma(\epsilon^4)\le-\epsilon^2/5\). On the \(j\) derivative slots of the commuted equation the additional principal action is pullback by \(d\Psi_s\), while all remaining factors multiply strictly lower derivatives. Thus the same finite triangular integration as in GC-017c gives, for \(S_s=\exp(s\mathcal L_*)\),
\[
        \|S_s\|_{C^{J_*}\to C^{J_*}}
                       \le C_{\epsilon,\gamma,J_*}e^{-\epsilon^2s/8}.
                                                               \tag{5}
\]
The transport preserves trace-free tensors. This proof uses only upper bounds on forward-flow derivatives and the already proved data bounds.

Consequently
\[
 H_0=-\int_0^\infty S_s F_*\,ds,\qquad
 H_*(\lambda)=H_0-S_{\log(a_0/\lambda)}H_0,\quad 0<\lambda\le a_0
                                                               \tag{6}
\]
are well-defined. They satisfy
\[
 \mathcal L_*H_0=F_*,\qquad
   (\lambda\partial_\lambda+\mathcal L_*)H_*=F_*,\qquad H_*(a_0)=0.
\]
The stationary solution is unique in the regular class. The difference \(H_*-H_0\) is \(O_{\epsilon,\gamma,a_0}(\lambda^{\epsilon^2/8})\) with the required angular and conormal derivatives, paying one angular order per \(\lambda\partial_\lambda\). Independently of the constants in (5), the regular-coefficient transport estimate from zero terminal data gives
\[
       \|(\lambda\partial_\lambda)^iH_*(\lambda)\|_{C^j}
                 \le C_{i,j,\gamma}\epsilon\lambda^{-1/1000}.
                                                               \tag{7}
\]
For \(i=0\) one uses \(C_{j,\gamma}\epsilon\,s e^{C_{j,\gamma}\epsilon s}\) with \(s=\log(a_0/\lambda)\), choosing \(\epsilon\) sufficiently small after every order. For higher \(i\) use the equation. No uniform smallness of \(H_0\) has been inferred.

## GC-025c. Initial free data, actual near spacetime and traces

Use the old variables of GC-010, \(r=-u,\ \lambda=v/r,\ \tau=-\log r\) with \(u<0,\ v\ge0\). Use the power coordinate \(y=v^{1-2\kappa}/(1-2\kappa)\) and lapse \(\Omega_{\rm pow}=v^\kappa\Omega_{\rm old}\). On \(v=0\) prescribe exactly
\[
       \gamma=r^2 q,\qquad b=B/r,\qquad \Omega_{\rm pow}=r^\kappa.
\]
The direct incoming form with multiplier \(\Omega_{\rm pow}\) is \(\tfrac12(\partial_u+\mathcal L_b)\gamma=rY_0\) in coordinate indices. The direct normalized nonaffinity is \(P_0=\kappa/2\) because \((\partial_u+b)\log\Omega_{\rm pow}=-\kappa/r\). The normalized incoming expansion is \(\mu_0\). Substitution in the incoming Raychaudhuri equation gives exactly (1), so the full incoming free data obey the vacuum constraint on every compact interval. At \(u=-1,y=0\) prescribe the torsion \(\zeta=\eta_0\), which is the correct value since the angular logarithmic lapse derivative is zero.

On \(u=-1\) take \(\Omega_{\rm pow}=1\) and solve
\[
 \partial_y g=Cg+2\mathcal H(g),\qquad
 \partial_y C=-C^2/2-|\mathcal H(g)|_g^2,\qquad
 (g,C)|_{y=0}=(q,C_0),\qquad
 \mathcal H(g)_{AB}=(H_*(v))_{C(A} q^{CD}g_{B)D}.             \tag{8}
\]
Here \(g=\gamma\) at \(r=1\). The symmetrization has weight \(1/2\); the \(g\)-trace vanishes because \(H_*\) is \(q\)-trace free. Thus these are the direct metric evolution and affine Raychaudhuri equations. For the required finite angular \(C^j\) norm the right hand sides and their Lipschitz constants on a fixed small neighborhood of \((q,2)\) are bounded by \(C_j(1+\|H_*\|_{C^j}^2)\). In the measure \(dy=v^{-2\kappa}dv\) the integral over \(0\le v\le a_0\) can be made uniformly small by (7). Take \(a_0\) small first and \(\epsilon\) small after it. The ordinary integral contraction gives a unique positive definite solution there. The trace of the shear at the corner is precisely \(H_0\) by (6).

The regularity needed in GC-018a also follows. For every fixed seed \(g,C\) have bounded continuous first \(y\)-derivatives up to zero in the required angular orders. Differentiation of (6) gives
\[
 \partial_y H_*(v(y))
     =O_{\epsilon,\gamma,a_0}\!\left(
                 y^{-1+\epsilon^2/(8(1-2\kappa))}\right).
\]
The relation here is \(y\partial_y=(1-2\kappa)^{-1}v\partial_v\). Differentiating (8) once therefore proves (2) of GC-018 for the determinant-normalized \(c\), with any indicated smaller \(\sigma>0\). At \(y>0\), ordinary derivatives through the required finite order follow by (6)–(8). The incoming data have all needed finite orders to the corner. On compact initial intervals \(-1\le u\le u_*<0\) the angle map \(\partial_u\Phi=(B/r)\circ\Phi\) and parameter \(\tilde u=\int_{-1}^u(-s)^{2\kappa}ds\) are regular with nondegenerate inverse. They put the lapse equal to one on both faces and the incoming shift equal to zero as required by GC-018. The conformal classes, direct expansions, positive metrics and torsion supply exactly the free data there, with Raychaudhuri (1) of GC-018 on both faces. All smooth approximants and the compactness argument of that proof consequently apply at the fixed seed.

For precision the following is the dependency order for this application.

* GC-018a–c constructs smooth approximants on initial strips and controlled temporal sublevels, with exact limiting vacuum equations, without using any SR interior. Its data requirements are exactly those checked above. Positivity on the two initial compact segments suffices for the corner approximations. The only direct singular estimate used there is the preceding integrable bound on the derivative of \(H_*\).
* For any exact limit on such a sublevel, the incoming conjugate fields coincide with the homogeneous values \(\eta_0,C_0,H_0\). Indeed at \(\tau=0\) these are the actual corner values. The incoming transports in GC-016a item 2, obtained by the direct vacuum equations and passage to the boundary, are triangular in this order and have these constant-in-\(\tau\) solutions by (4), (6). In the first of those transports \(\bar\eta=-\eta\) because \(W_0=1\). Uniqueness of each ordinary linear transport on finite \(\tau\) intervals proves coincidence. This argument goes **forward from the original corner**, without any interior junction assumption. The incoming extreme \(F_0\) is fixed by incoming Sachs and the direct data. In particular no independent extra arbitrary curvature value is being imposed.
* The uniform small-data hypotheses of GC-010 are now satisfied with \(d=C_{\gamma,j}\epsilon\). The \(d\)-bounds concern \(g_0-q,\ B,\ W_0-1,\ P_0,\eta_0,\ C_0-2\), the incoming geometry, the homogeneous right hand sides and (7). They do not concern the unweighted value of \(H_0\). Identity (11) and consistency (14)–(15) in GC-010 use the linear frozen equation (6), the stationary equations (1), (4) and the direct outgoing equations (8). The qualitative cutoff bounds at finite \(u_*\) follow from GC-018c. None of these steps requires a prior metric at negative old \(v\).
* Apply the GC-010 bootstrap to these exact limits, with the regular wedge argument GC-016e. The first-hit and continuation argument of GC-018d then applies unchanged. Its bound on the original outgoing form through the singular edge uses (5)–(6) at the fixed seed, not a small uniform \(C^0\) estimate. Its uniqueness input GC-001 depends only on the two initial sheets and corner. Cover the desired region by compact lower rectangles and use that uniqueness on overlaps.

In particular choose \(a_0<1/100\) sufficiently small and then the fixed ratio \(L=a_0^{-1}\), before decreasing the amplitude. One obtains a vacuum metric including \(0<v\le a_0,\ v/r\le L,\ -1\le u<0\) with the high finite scaled bounds. The application GC-010 (1) on \(u+v=0\) and its scaled collars is immediate. The region with \(v=r\le48a_0^2\) lies strictly inside the available near range. The spatial data solve the spacelike constraints as restrictions of this vacuum metric. For an explicit reserve use \(J,M,s\) as in the last paragraph on orders of GC-018, then \(J_*=4s+500\) in (5), \(k=2J_*+500\) in §a, increasing the starting integers first for any subsequent use. Only finitely many derivatives are lost in (3)–(4), (6)–(8); in particular each conormal differentiation of (6) costs one angular order. Choose \(\gamma\) for this \(J_*\) first, then \(a_0\) and finally the small amplitude.

## GC-025d. Boundary information available before constructing a cap

The exterior half of GC-011, with \(v_{\rm rev}=r,\ u_{\rm rev}=-\int_0^{v_{\rm old}}\Omega_{\rm old}^2\,dv_{\rm old}\), uses GC-010 on this side only. It therefore gives the conormal frame, regular connection and weighted curvature estimates (including \(W_3,W_4\) and the regular renormalized trace) up to the front on this side. The identities for the metric and its transverse derivative in GC-017d hold one-sided. For the positive-power trace of the outgoing shear in these formulas one uses (6), and to control \(\lambda\partial_\lambda\) of the difference with the frozen profile one uses the displayed equation for \(T(X-X_*)\) in GC-017d. The remaining original \(r\partial_u\) derivatives follow from the incoming equations and stationarity. In the affine changes of variables GC-017 (19), the dimensionless lapse factors and their inverses on the exterior side are bounded with the required conormals by GC-010. Thus the one-sided transverse derivative extends continuously with high tangential orders and has a locally integrable next transverse derivative. It is not necessary to assert two-sided equality here.

There is also a nonflatness test independent of a prior interior. The incoming Sachs formula gives
\[
 F_0=-\mathcal D_0Y_0-Y_0-Y_0^2-4P_0Y_0
                  =\tfrac12\epsilon S_q(\beta J)+O_\gamma(\epsilon^2)
\]
in the normalized screen. Indeed the derivative of the identity vanishes, and acting on \(Y_0+\mathrm{Id}\) the remaining drift and spin cost \(O_\gamma(\epsilon^2)\). On the plateau \(|F_0|=\epsilon/\sqrt2+O_\gamma(\epsilon^2)\). This is the regular extreme \(W_4\) up to frame convention in the reversed marking. The smallness weight does not conceal a zero curvature tensor there. In particular the exterior already has regular nonflat cells at arbitrarily small scales. To see uniform copies at a fixed positive ratio use \(F-F_0=O(e\lambda^\nu)\) from GC-010 for a fixed positive \(\nu\), uniform in scale, and take \(\lambda>0\) sufficiently small *at the fixed seed*. Alternatively a homogeneous cap inheriting the nonzero regular extreme trace has such a cell on its own side by continuity of that trace and homogeneity. This last statement is conditional only on the indicated trace and homogeneity.

The Hawking mass ratio at the boundary is positive of order \(\epsilon^2\). Integrating (4) gives \((1+2\kappa)\int C_0\,dA_q=8\pi-2\int|\eta_0|^2dA_q\) since \(\int B(C_0)=-\int D C_0\). With \(\check\rho=-1-C_0\mu_0/4\),
\[
 \int(-\check\rho)dA_q
       =\frac{8\pi\kappa+\int|\eta_0|^2\,dA_q}{1+2\kappa}
                    +\tfrac14\int(C_0-2)D\,dA_q
          \asymp_\gamma\epsilon^2 .
\]
The error term is \(O_\gamma(\epsilon^4)\). Divide by \(8\pi\) for mass divided by area radius. Both this statement and the nonzero incoming shear use the original homogeneous boundary cuts. If later using a different cut from an actual regular vertex, its normalization and identification require a further argument.

