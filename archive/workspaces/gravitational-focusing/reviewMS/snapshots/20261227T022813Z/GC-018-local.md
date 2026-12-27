# GC-018. A bounded-shear construction for the raw SR exterior on compact lower rectangles

**Claim and dependencies.** For the raw family of GC-017 §§a–e this replaces the rough local theorem and continuation hypothesis in GC-016 §§c,d,f. The proof needs GC-001 (elementary double-null identities and uniqueness), GC-010 (estimates for exact solutions), GC-016 §e (regular wedge estimate), and the actual data and frozen profile constructed in GC-017 §§a–c. In particular it makes no use of an exterior existence or regularity theorem of RSR. The external local existence inputs here can be taken to be Luk's **smooth** characteristic theorem near the two initial hypersurfaces with unit initial lapse, and the standard local spacelike Cauchy theorem for smooth vacuum data via the reduced wave equations. No smoothness across the rough characteristic itself is needed from either input. The exponents used for approximation below may depend on the fixed SR seed. All final scaled bounds are those of GC-010, with no inverse power of those exponents. Nothing here gives a far exterior theorem, or proves any assertion on the exterior side merely from homogeneity of the incoming data.

Fix \(a_0,L\) as in GC-016 §e and work on a compact lower rectangle
\[
 {\cal K}=[-1,u_*]\times[0,y_*]\times {\mathbb S}^2,\qquad
 y=(1-2\kappa)^{-1} v^{1-2\kappa},\quad
 -1<u_*<0,\quad 0<v_*\le a_0,\quad v_*/(-u_*)\le L.
\]
Here \(v_*\) corresponds to \(y_*\). In this note write \(\Omega\) for the **power-coordinate** lapse \(v^\kappa\Omega_{\rm old}\), and similarly for the Ricci coefficients. Write \(x=u+1\). The incoming data are
\[
 \gamma=r^2g_0,\qquad b=B/r,\qquad \Omega=r^\kappa,\quad r=-u,\qquad
 \zeta\big|_{x=y=0}=\eta_0 .
\]
The outgoing data have \(\Omega=1\) and are given by GC-016 (2) with the exact profile from GC-017 (15). In particular the normalized incoming shears are determined by the prescribed metric and shift, the outgoing expansion has precisely the prescribed corner value, and both Raychaudhuri equations hold. These are consequences of the interior constraint and the outgoing ODE, not independent assumptions.

For any prescribed high finite order with reserve as below there is a unique solution on \({\cal K}\) in the high-angular class of GC-001. Its metric and Ricci coefficients have many continuous angular derivatives, the metric is \(C^{1,\sigma}\) and on the open side \(y>0\) it has the desired high ordinary finite regularity. Here \(\sigma>0\) may depend on the seed. The second coordinate derivatives of the metric are locally integrable through \(y=0\). Both the a priori estimates of GC-010 and the regular wedge estimate apply on this rectangle. These solutions patch, giving the required genuine exterior including a fixed relative neighborhood of the punctured spatial slice. The statement on \(C^{1,\sigma}\) concerns this exterior **on its own side** in the power chart. For the junction one uses the affine chart of GC-017 §d.

## GC-018a. Initial data, approximation, and the only characteristic existence input

Use the coordinate change
\[
 \tilde u=\int_{-1}^u(-s)^{2\kappa}\,ds,\qquad
 \theta=\Phi(u,\tilde\theta),\quad
 \partial_u\Phi=(B/r)\circ\Phi,\quad \Phi(-1,\tilde\theta)=\tilde\theta.
\]
It preserves the outgoing angular convention throughout, makes \(b=0\) on the incoming initial face and gives \(\tilde\Omega=r^{-\kappa}\Omega=1\) on **both** faces. The boost is angle independent and equals one at the corner. All Jacobians and inverses at the required orders are bounded on the fixed rectangle. In this chart the free data are the corner metric, two expansions and torsion, and the determinant-normalized angular metrics on both faces. For normalization fix the round area form and write \(\gamma=\varphi^2 c\), \(\det c=\det q\). With \(z\) the corresponding affine parameter on either face,
\[
 \varphi''=-\tfrac18 |c'|_c^2\varphi,\qquad
 \varphi(0)=(\det_q\gamma_0)^{1/4},\qquad
 \varphi'(0)=\tfrac12(\operatorname{tr}\chi_{\rm face})(0)\varphi(0).
                                                               \tag{1}
\]
The shift on the incoming face vanishes, so no extra angular transport occurs in (1).

The exact incoming \(c\) has arbitrarily high **preassigned** finite regularity. On the outgoing face \(c,c_y\) have many continuous angular derivatives up to \(y=0\), and in those angular norms
\[
 \|c_{yy}\|\le C_\epsilon y^{-1+\sigma},\qquad
 0<\sigma<\min\{1/2,\epsilon^2/[8(1-2\kappa)]\}.                 \tag{2}
\]
Indeed \(y\partial_y=(1-2\kappa)^{-1}v\partial_v\), so the profile error and its first conormal derivative have the required positive-power gain by GC-017 (14)–(15). In (2) of GC-016 the singular measure \(v^{-2\kappa}dv\) is exactly \(dy\), and all remaining coefficient derivatives are bounded apart from the derivative of the profile. In particular the outgoing extreme curvature is integrable on the initial cone at fixed seed. None of these estimates assumes that the limiting shear vanishes.

Here is an explicit smooth approximation. Put \(L_c=\log(q^{-1}c)\), a fixed-background trace-free self-adjoint endomorphism. First on the outgoing face replace \(L_c(y)\) near zero by
\[
 L_c(0)+yL_c'(0)+\chi(y/\delta)
                  (L_c(y)-L_c(0)-yL_c'(0)),
\]
with \(\chi=0\) up to one and \(\chi=1\) from two on. The bracket is \(O_\epsilon(y^{1+\sigma})\), its derivative \(O_\epsilon(y^\sigma)\), so (2) persists uniformly in \(\delta\). Approximate this and the incoming log metric by smooth fields in the prescribed finite orders. At fixed \(\delta\) use mollification in charts with partition of unity and fixed algebraic projection. Take the error in \(C^2\) in the parameters with the required angular derivatives \(o(1)\), and similarly take sufficiently small errors in the higher available finite orders on the cut-off data. Adjust at the corner by adding a constant in the null parameter, small with all required angular derivatives, to make both log metrics equal to a common approximation of \(L_c(0)\). Exponentiate, approximate the corner \(\varphi\), expansions and torsion, and solve (1). The exact \(\varphi\)'s have positive infima on the two compact segments. By ODE convergence the approximate metrics are positive there as well. Their first tangential parameter derivatives converge uniformly through the rough endpoint with the required angular derivatives. Higher ordinary derivatives converge on compact subsets of the open smooth side, and all required incoming orders converge up to the corner. The angular relabeling for the inverse transformation can use smooth approximations of \(B\), with the original power of \(r\). This produces smooth data in the original chart too. All limits below may use a sequence \(\delta\downarrow0\) with the smoothing errors chosen as stated.

The full initial quantities needed for the estimates are determined on the two faces. For example the direct form and direct nonaffinity are metric derivatives there. On \(x=0\) the equation \(V\eta=Z+p(2d\log\Omega-\eta)\) of GC-001 fixes both torsions, hence the shift by \(Vb\). The equation for \(V\bar p\) fixes the conjugate expansion, then \(V(\Omega Y)\) the conjugate shear and \(V\bar\omega\) the remaining nonaffinity after using Gauss. The incoming face has the interchanged equations using \(U\) and its already prescribed shift. The corner initial values for the conjugates are the direct ones from the other face. Thus all these quantities converge uniformly in high angular norms on both axes, at a cost of a fixed number of angular derivatives. This assertion uses no differentiability in \(y\) of the outgoing shear. It includes \(K\), the torsion curls and divergences, and the angular derivatives entering the Codazzi equations. The incoming direct data admit all the needed ordinary incoming derivatives uniformly.

**External theorem check.** In the normalized chart each smooth approximation satisfies the regular-data hypotheses of Luk, arXiv:1107.0898, §§2.1, 2.3, Definition 2 and Theorem 2 with the reversed version stated immediately after it, or Theorem 1. Positivity, smoothness and (1) give exactly the free data and direct constraints. Any curvature norms appearing in that theorem are finite for the individual smooth data. The smooth solution therefore exists on strips along both *entire* initial segments, with a positive width possibly depending on the approximation. This much suffices for the proof below. The only spacelike existence input will be used away from both original axes.

In fact Luk–Rodnianski, arXiv:1301.1072v2, §§2.1–2.2 and Theorem 3 (pp. 29–30), gives strips of uniform positive width for these approximations at each **fixed** seed and rectangle. It is their theorem in the larger class of data, not the special jump-data theorem. Both initial lapses are one and the incoming shift vanishes in the normalized chart. On a fixed finite regular atlas the metric bounds and determinant lower bounds hold. The norms \({\cal O}_0\) in that theorem are bounded by the uniform angular bounds through order three on all the Ricci coefficients on the two faces. The norms \({\cal R}_0\) are bounded by angular order two of the renormalized curvature, since \(\beta,\bar\beta\) are obtained by Codazzi, \(\check\rho\) by Gauss and \(\check\sigma\) by the torsion curl and algebraic shear terms. The same arguments give convergence of the initial norms, as well as convergence of the initial metrics in \(L^\infty\) of the respective null parameter with values in angular \(W^{3,\infty}(\mathbb S^2)\). Their theorem explicitly includes the sequence of smooth spacetimes on that common region. Neither extreme curvature enters \({\cal R}_0\). We need no higher regularity assertion about their limiting spacetime. No use is made of applying a unit-lapse theorem to a translated initial pair with angle-dependent lapse. In particular this proof need not interpret the more general characteristic-data discussion of arXiv:2009.08968v1 §§3.1–3.2 as a continuation theorem.

## GC-018b. High angular estimates on a temporal sublevel under a low angular bound

Return to \((x,y)\) on \({\cal K}\). Use \(U=\partial_x+\mathcal L_b,\ V=\partial_y\), a fixed round derivative \(D\), and the notation of GC-001. For clarity, \(X,Y\) in this section are the two unweighted trace-free second fundamental forms and the barred quantities use the incoming normal. Define
\[
 \begin{gathered}
 \theta=\operatorname{tr}\chi,\quad p=\Omega\theta,\quad P=\Omega^{-1}\theta,
 \qquad \bar\theta,\bar p,\bar P\ \text{analogously},\\
 Z=\operatorname{div}(\Omega X)-\tfrac12dp,\quad
 \bar Z=\operatorname{div}(\Omega Y)-\tfrac12d\bar p,\quad
 T=\operatorname{curl}\eta=-\operatorname{curl}\bar\eta,\quad
 \mu=K-\operatorname{div}\eta,\quad\bar\mu=K-\operatorname{div}\bar\eta,\\
 A_0=(\Omega X,\bar P,d\bar P,\bar\mu,\bar\eta,\omega),\\
 B_0=(\Omega Y,P,dP,\mu,\eta,\bar\omega,\gamma,D\gamma,b,Db,\Omega),\qquad
 {\cal F}=(A_0,B_0,Z,\bar Z,K,T).
 \end{gathered}
\]
Here \(K\) is the Gauss curvature. In particular \(P,T\) in this note are *not* the rescaled unknown and conormal derivative of GC-010. The following is a smooth a priori estimate on any lower closed region, i.e. one containing the entire lower rectangle of each point. Assume there
\[
  1+\|{\cal F}\|_{H^8(q)}
       +\|\gamma^{-1}\|_{L^\infty(q)}+\|\Omega^{-1}\|_\infty \le B_* . \tag{3}
\]
The constant in (3) can be large. At this step it is independent of the approximation number. Denote \(1+\|{\cal F}\|_{H^s(q)}\) by \(N_s\), for \(s\ge8\).

GC-001 proves the system
\[
 \begin{array}{ll}
 UA_0={\cal R},&VB_0={\cal R},\\
 UZ=\Omega^2(dK+JdT)+{\cal R},&V\bar Z=\Omega^2(dK-JdT)+{\cal R},\\
 VK=\operatorname{div}Z+{\cal R},&UK=\operatorname{div}\bar Z+{\cal R},\\
 VT=\operatorname{curl}Z+{\cal R},&UT=-\operatorname{curl}\bar Z+{\cal R}.
 \end{array}                                                     \tag{4}
\]
Here \(Jdh=(-\partial_2 h,\partial_1 h)\) in an oriented orthonormal frame. Each remainder is smooth algebraic in \({\cal F}\), the inverses, fixed background coefficients and \(D(\Omega X),D(\Omega Y),D\eta,D\bar\eta\). This follows from the direct and cross transports and curvature variation. The factors of \(\Omega\) in \(Z,\bar Z\) cancel the mixed nonaffinity terms before taking a divergence. In particular there is no \(D\omega\) or \(D\bar\omega\) in these remainders.

The angular Hodge estimate at order \(s\) is
\[
 \|D(\Omega X),D(\Omega Y),D\eta,D\bar\eta\|_{H^s(q)}
     +\|{\cal R}\|_{H^s(q)}\le C_{s,B_*}N_s .                    \tag{5}
\]
Here are details about commutation with the fixed connection. The Hodge operators are div on a trace-free tensor and div-curl on a one-form. Their undifferentiated estimates follow from the integration by parts identities in GC-001. Localize on a fixed finite atlas and treat each commuted derivative slot in fixed local components, so that only the final tensor slots enter those identities. Differentiating cutoffs gives lower-order terms. Commute \(D^s\) through a first-order Hodge operator. The leading-coefficient commutator has \(L^2\) norm bounded by a constant times
\[
 \|D\gamma^{\pm1}\|_\infty\|h\|_{H^s}
     +\|\gamma^{\pm1}\|_{H^s}\|Dh\|_\infty+\|h\|_{H^s}
\]
for the field \(h\) in question. The zeroth-order coefficient contains \(D\gamma\), whose \(H^s\) norm is included in \(N_s\). For a tensor the trace of \(D^s h\) is a commutator, using \(\operatorname{tr}_\gamma h=0\). Its first derivative costs at most \(D^{s+1}\gamma\) times \(h\) or \(D\gamma\) times \(D^s h\), with the intermediate products bounded by the same Sobolev product estimates. Thus the discarded trace has \(H^1\) norm \(\le C_{s,B_*}N_s\). These are fixed-sphere Sobolev–Moser inequalities, using the \(L^\infty\) bounds from (3). The right sides of the Hodge equations through order \(s\) are controlled by the definitions of \(Z,\bar Z,\mu,\bar\mu,T\), \(dp=\Omega^2dP+2p\,d\log\Omega\) and \(2d\log\Omega=\eta+\bar\eta\). This proves (5) including the product estimate for \({\cal R}\).

Use the sum of squared angular norms through order \(s\) with derivative slots paired by \(q\), remaining slots and area by \(\gamma\). Denote this sum for \(A_0,Z\), plus the analogous terms for \(K,T\) with weight \(\Omega^2\), by \(E_x\), and use \(B_0,\bar Z,K,T\) for \(E_y\) with the same weights. Commuting (4) with fixed \(D\)'s gives
\[
 \partial_x E_x+\partial_y E_y
          \le C_{s,B_*}(1+E_x+E_y).                               \tag{6}
\]
Indeed pair \(UZ\) with \(VK,VT\) and \(V\bar Z\) with \(UK,UT\), using the two adjoint cancellations in GC-001. No second derivatives in the null directions are taken. Differentiating \(\gamma,\Omega,dA_\gamma\) in this calculation uses their two defining first derivatives. The shift transport is integrated by parts on the angular sphere. One can treat the new \(D\) slots by the background connection, putting the derivatives of the fixed coefficients or a Lie derivative of \(q\) into the remainders. The commutators with \(b\cdot D\) and the Hodge principal symbols use the same first-order estimates as for (5), and the zeroth-order Lie actions involve \(Db\), already in \({\cal F}\). The variable factor \(\Omega^2\) costs at most its first derivative in the uncommuted integration by parts. This verifies (6) without assuming a bound on a null derivative of either shear.

Integrate (6) with weight \(\exp(-C'(x+y))\) on every lower rectangle, with \(C'\) larger than the coefficient on the right. By the initial angular bounds this gives a uniform constant \(C\) depending on the fixed compact rectangle, \(s,B_*\) and the initial bounds such that
\[
 \int_0^y E_x(x,y')\,dy'+\int_0^x E_y(x',y)\,dx'\le C              \tag{7}
\]
at each endpoint. Impose the initial bounds through order \(s\) in sphere norms. Then
\[
                   \sup_{\cal K'\,}N_{s-1}\le C'                  \tag{8}
\]
on the lower region \({\cal K}'\) under consideration. To see this, integrate the \(U\) equations for \(A_0,Z\), the \(V\) equations for \(B_0,\bar Z\), and either pair for \(K,T\) at angular order \(s-1\), assuming \(s\ge 10\). In the \(U\) integrations the principal derivative on \(K,T\) or \(\bar Z\) has its full order-\(s\) norm controlled in \(L^2(dx')\) by the **second** integral in (7). In the \(V\) integrations the derivative on \(K,T\) or \(Z\) has its full norm in \(L^2(dy')\) by the **first** integral there. The zeroth-order terms and coefficient commutators are bounded by \(C N_{s-1}\) by (5) and the same transport estimates. More explicitly the differential inequality for the \(H^{s-1}\) norm along \(U\) uses integration by parts on \(b\cdot D\) and a commutator controlled by \(C N_{s-1}\), so requires no spare derivative on the transported variable. With \(S(t)=\sup_{x+y\le t} N_{s-1}\) on the given region, (7) and Cauchy–Schwarz now give \(S(t)\le C+C\int_0^t S(t')\,dt'\). This proves (8) by Gronwall. All constants are independent of the length or shape of a shrinking terminal slice.

## GC-018c. Ordinary derivatives, compactness and spacelike continuation

We give a direct qualitative derivative argument, avoiding even a rough interpretation of a Bianchi trace. In this section keep (3) and (8). Form the smaller lists
\[
 {\cal A}=(\Omega X,\omega),\qquad {\cal B}=(\Omega Y,\bar\omega),
 \qquad {\cal C}=(\gamma,\Omega,p,\bar p,\eta,\bar\eta).
\]
They and \(b\) determine all of \({\cal F}\) by at most two angular derivatives. On a compact rectangle satisfying (3), the following schematic structure is enough. The symbol \(j_D^i\) includes all fixed angular derivatives through order \(i\).
\[
 \begin{aligned}
 (\partial_x+b\cdot D){\cal A}
     &= f({\cal A},{\cal B},j_D^2{\cal C},j_D^1 b),\\
 \partial_y{\cal B}
     &= g({\cal A},{\cal B},j_D^2{\cal C}),\\
 (\partial_x{\cal C},\partial_y{\cal C})
     &= h(j_D^1{\cal A},j_D^1{\cal B},j_D^2{\cal C},j_D^1 b),\\
 \partial_y b&=k({\cal C}).
 \end{aligned}                                                     \tag{9}
\]
All displayed kernels are smooth functions on the positive-metric and positive-lapse region, with fixed background coefficients. For the first two equations use the mixed shear and nonaffinity equations and substitute Gauss for \(\rho\). For \(p,\bar p\) use both the direct and cross equations. For \(\eta,\bar\eta\) the two missing equations are \(U\eta=-4d(\Omega\bar\omega)-U\bar\eta\) and \(V\bar\eta=-4d(\Omega\omega)-V\eta\), since \(d\) on scalars commutes with Lie transport. In particular \(f\) contains no angular derivative of \({\cal A}\) and \(g\) none of \({\cal B}\). The shift kernel uses \(\zeta=(\eta-\bar\eta)/2\).

First consider a fixed smooth approximation. All finite angular orders in (8) are available, with constants allowed to depend on the approximation at orders beyond those of the exact data. All ordinary derivatives remain bounded up to a terminal sublevel of \(x+y\) on which (3) holds. More generally the following bounds are uniform over approximations through any prescribed finite order with enough angular reserve.

* Pure \(\partial_x^m\) derivatives of all four lists are bounded up to \(y=0\). Inductively obtain \(\partial_x^m {\cal A},\partial_x^m{\cal C}\) from (9) using derivatives through \(m-1\). Next integrate \(\partial_y\partial_x^m b=\partial_x^m k({\cal C})\) from the prescribed incoming shift. Finally differentiate the second equation in (9) \(m\) times in \(x\). This is linear in \(\partial_x^m{\cal B}\), with all other coefficients and sources obtained already. Integrate from \(y=0\) using the incoming direct data. The same induction applies after angular differentiation, in descending available angular orders.
* For pure \(\partial_y^m\), first use the last three equations to obtain the derivatives of \({\cal B},{\cal C},b\) from lower orders. Commuting \(\partial_y^m\) into the first equation gives an incoming transport, linear in \(\partial_y^m{\cal A}\). The drift commutator uses an angular derivative on a lower \(y\) order of \({\cal A}\). Its initial value is given on \(x=0\). For \(m=1\), (2) and the bounded derivatives just obtained give
\[
             \|\partial_y{\cal A}(x,y)\|_{H^{s-10}}\le C y^{-1+\sigma}.
                                                                    \tag{10}
\]
This follows by the linear transport estimate at each fixed \(y>0\) on the finite \(x\)-interval, with no singular coefficients in its homogeneous part. For \(m>1\), work on \(y\ge y_0>0\) and use the prescribed uniform higher initial bounds there. For an individual smooth approximation the argument works all the way to \(y=0\) with its own constants. The remaining \(y\) derivatives of the metric through second order are controlled directly by (9) and (10).
* For mixed derivatives, one \(x\) derivative of \({\cal A},{\cal C}\), or one \(y\) derivative of \({\cal B},b\), removes one null derivative by (9), leaving strictly lower total order. On \(y\ge y_0>0\) this completes the induction. The proof costs at most eight spare angular orders per null derivative in addition to the ten in (10). For example the \(\partial_x^m{\cal C}\) source takes at most two orders, \(k\) none, and then \(\partial_x^m g\) at most two more. For \(\partial_y^m{\cal A}\) one needs two for the other lists, two more in \(f\), and one for the drift. Products are in angular Sobolev algebras and the linear transport bounds cost at most one additional angular derivative on the smooth coefficients. The stated reserve is deliberately larger.

The first derivatives in \(x\), the \(y\) estimates (9)–(10) and high angular bounds give a uniform modulus of continuity of all four lists, and hence of \({\cal F}\), including into \(H^8(q)\). For instance along a \(y\)-segment integrate \(y^{-1+\sigma}\), and join arbitrary points in the parameter domain by taking their componentwise minimum as intermediate point. All such segments remain in a lower closed region. Standard angular compactness and this modulus give subsequential convergence uniformly into lower angular spaces on limiting closed temporal sublevels. If the times \(t_n\to t_0\) vary, the domains are the nested sublevels \({\cal K}\cap\{x+y\le t_n\}\), with \(t_n\) not necessarily monotone. One can take a convergent subsequence first on compact subsets with \(x+y<t_0\) and then use the common modulus to obtain continuous limits at \(t_0\) and convergence along every sequence approaching those endpoints. The case \(t_0=0\) follows directly from the corner data and the modulus. This argument also works for any subset of the higher ordinary derivatives on \(y\ge y_0>0\) leaving one derivative in reserve, and for pure \(x\) derivatives through the incoming edge by (9) and (10). In the latter assertion commute \(x\) first in the \(y\) equations. For \({\cal A}\) use its \(x\) equation and induction on \(x\)-order after one \(y\) differentiation.

The resulting limit has the exact data. It is a classical vacuum solution to the needed order at every \(y>0\), and (9) and all needed angular equations follow by direct integration on the axes as well. The metric first derivatives are continuous through \(y=0\) by the metric equations and the bound on \(\partial_x b\). Its second derivatives are \(O_\epsilon(y^{-1+\sigma})\) there. In particular no weak limit of an uncontrolled shear square enters. For GC-010 the incoming extreme \(F\) is a bounded continuous function in high angular spaces on each such compact sublevel, from the incoming direct shear equation and the pure \(x\) derivative bounds. Its trace is exactly that determined by \(Y_0\) and its incoming derivative. This also follows by integrating the outgoing equation for \(F\), but requires no weak Bianchi hypothesis. All qualitative positive-\(v\) and trace regularity used at GC-010c is now available. The uniform scaled estimates will be applied only to this exact limit.

### Smooth continuation on a temporal sublevel

For an individual approximation suppose the solution is constructed on \(x+y<t_0\) in \({\cal K}\), with (3), and \(0<t_0<x_*+y_*\). It is understood to coincide with the smooth collars from §a. Uniqueness on overlaps holds by GC-001 on each lower rectangle. By (7)–(9) at every finite order the metric is uniformly nondegenerate and all coordinate derivatives are bounded up to the level \(t_0\). Here and only here constants can depend arbitrarily on the approximation. We justify extension as an actual smooth vacuum, including at artificial outflow edges.

Use \(t=x+y\) and \(x\) as coordinates on the two-dimensional parameter domain. Then \(g^{-1}(dt,dt)=-\Omega^{-2}<0\). A cut \(t=t'<t_0\) has parameter interval
\[
                  \max(0,t'-y_*)\le x\le\min(t',x_*).
\]
Its length has a positive lower bound as \(t'\uparrow t_0\), since both \(x_*,y_*\) are positive and \(t_0\) is strictly below their sum. Its induced vacuum data and coordinate coefficients have uniformly bounded smooth norms to any specified order, with a uniform spacelike margin from (3). By the usual local smooth spacelike Cauchy theorem the solution extends for a time independent of \(t'\) near this level, on the domain determined by the old cut. Here is a detailed version of the boundary and gauge argument.

1. On the cut use vacuum initial data in a reduced wave system. Use a smooth reference connection or local charts. The initial lapse and shift can be chosen to keep a uniform spacelike margin, and their normal-time derivatives fixed by vanishing of the wave gauge constraint. All needed data then have uniform Sobolev bounds. At a cut endpoint one can extend these reduced Cauchy data smoothly across a slightly larger interval with a uniform bound in any fixed finite Sobolev order needed by local existence, by a standard half-interval extension operator and compactness of the angular sphere. The positive metric conditions persist on a uniform collar by the first derivative bounds. The extensions are **only** for the reduced wave system. They need not solve constraints beyond the old cut. Local existence for quasilinear wave equations and finite propagation give a uniform time of reduced existence and uniform \(C^3\) bounds, using sufficiently many of the available initial orders. The wave gauge constraint satisfies its homogeneous wave equation with zero Cauchy data on the old cut by the vacuum constraints. Consequently the reduced solution is vacuum in its domain of dependence, with the usual one-sided boundary interpretation.
2. Recover the two original optical functions by their cut values \(x,t'-x\) and the future-increasing eikonal branches, and propagate the cut angles by the outgoing null normal of \(x\). The data are on a spacelike surface, so the initial roots are fixed by their nonzero spatial gradients and the time choice. They give the original two null normals on the cut and an invertible coordinate system there. On a uniform short interval they are obtained by the smooth characteristic ODEs for the eikonal equations and angular transport. Invertibility and the time orientation persist uniformly. To see uniformity one may work on a slightly larger cut using \(x,t'-x\) across its endpoints. In a fixed finite atlas, bounded derivatives of the metric and the initial data give a uniformly bounded derivative of each geodesic flow and its first variation over this short interval. Its spatial map at zero time is the identity. For short time it is injective by the uniform local inverse estimates on the compact cut, separating pairs outside those local charts by their original positive separation. The same reasoning applies to the combined optical and transported angular map. On a smaller uniform time interval the new \(t=x+y\) is a time coordinate and the image contains a full neighborhood of the original cut up to that time, using the larger cut for this construction.
3. The upper edges \(x=x_*\) and \(y=y_*\) are null and are outflow boundaries in these coordinates. In fact along every past causal curve \(x,y\) are nonincreasing. In the reconstructed uniform neighborhood, a past causal curve from a point with \(x\le x_*,y\le y_*\) and \(x,y>2d\) at \(t\le t'+d\) reaches the old cut without leaving its parameter interval. Indeed each decrease is bounded by the total decrease of \(t\), hence at most \(d\). The same inequalities keep the curve away from the outer boundary of the artificially enlarged chart. On a compact slab a causal curve parametrized by the temporal coordinate has bounded speed and extends to the lower cut. Thus the vacuum conclusion in step 1 applies to the whole required middle portion, even when one artificial outflow boundary is present. Smoothness up to the upper boundaries follows by restriction.
4. Choose \(d>0\) smaller than these uniform times and much smaller than the widths of the smooth initial collars of this approximation. Use those collars near \(x=0\) or \(y=0\), and the spacelike development where \(x,y>2d\). On a narrower overlap within either collar the same past argument stays in the collar, since the corresponding small coordinate only decreases. Cauchy uniqueness and uniqueness for the optical and angular transport equations therefore give agreement there and with the old solution on their common past. In particular one can patch with overlaps using collar widths a fixed multiple of \(d\). Taking \(t'\) sufficiently close to \(t_0\) now extends strictly beyond \(t_0\).

At \(t_0=x_*+y_*\) no extension beyond the terminal corner is required. The bounded derivatives supply the one-sided limits there. This proves the claimed continuation criterion for the smooth approximations while the low bound (3) holds. The use of outflow is confined to the upper edges. There is no spacelike-extension argument into the future of a missing part of an initial characteristic.

## GC-018d. First-hit argument and dependency closure

Consider any exact solution on a lower temporal sublevel, with the qualitative regularity of §c and the prescribed exact traces. In the GC-010 gauge its homogeneous incoming data follow from the boundary transports of GC-016 §a or directly from (9) and uniqueness of the triangular transport with the stationary corner values from GC-017. Its positive-\(v\) classical equations imply the full Bianchi identities. All qualitative angular bounds for GC-010c hold by §c and the compact positive lower bound of \(r\). In particular \(U,\mathfrak a,\mathfrak c\) there can be formed from the metric by parallel transport and angular and incoming differentiation, with bounded angular norms on each compact rectangle under consideration. The outgoing derivative of \(H\) can be singular. The cutoff proof of GC-010c controls the *subtracted* field, using the prescribed \(H_*\), the bounded incoming traces and positive-side transport. It does not need a uniform estimate on the unweighted outgoing extreme. Every lower rectangle ending in the given sublevel lies in that sublevel. The angular and conormal estimates GC-010 and regular shrinking wedge argument GC-016 §e apply there, with constants independent of where the sublevel ended. At a terminal upper boundary take one-sided limits from below. No auxiliary local norm enters their final constants.

Consequently the left side of (3) for this exact solution is bounded by a constant \(B_0\) depending only on the fixed seed, rectangle and prescribed orders, **independent** of (3) used to produce a subsequential limit. To check this last assertion in the power chart, use
\[
 \Omega=r^\kappa W,\qquad
 \chi=r^{\kappa-1}W X_{\rm old},\qquad
 \bar\chi=r^{-1-\kappa}W^{-1}Y_{\rm old},\qquad
 \bar\omega=r^{-1-\kappa}W^{-1}P_{\rm old}
\]
in physical orthonormal components, with \(X_{\rm old},Y_{\rm old},P_{\rm old}\) the scaled variables of GC-010. All these quantities, the metric, torsions and shift are bounded in high angular norms by the scaled estimates and compact lower bound for \(r\). For \(X_{\rm old}\) at the singular edge use the **finite** bound for the frozen profile at fixed seed plus its small remainder, as distinct from the weighted smallness bound. Finally \(U\omega=\Omega(\rho/2+2\bar\omega\omega+|\bar\eta|^2/2-\eta\cdot\bar\eta)\) is an ordinary linear transport with bounded angular coefficients by Gauss. Its initial value vanishes. This gives the remaining bound on \(\omega\). The algebraic and angular definitions of \({\cal F}\) use at most two further angular derivatives. Thus \(B_0\) exists independently of the qualitative compactness constants. Increase it to cover both full initial segments if necessary. The symbol \(B_0\) in this paragraph denotes a scalar upper bound, unrelated to the earlier list of fields or boundary shift.

Choose \(B_*>2B_0+2\). For large approximation number the initial values in (3) are strictly below \(B_*/2\). Starting on the smooth collars, increase \(t=x+y\) up to \(x_*+y_*\), stopping on the first sphere on which the left side of (3) reaches \(B_*\). By §c a smooth continuation cannot fail first while this low bound holds. In particular a supremal sublevel with a gap to the terminal corner and no strict low-bound improvement would attain a first hit by continuity on its closure. If a sequence of approximations had first hits, extract a subsequence of the hit times and spheres. All estimates through §c hold uniformly on those sublevels through the fixed reserved orders. Their subsequential limit is an exact solution with the prescribed traces on the limiting sublevel. At a hit on an initial face (including the degenerate sublevel \(t=0\)) the common modulus and uniform initial convergence already give a contradiction. Otherwise the preceding exact bound \(B_0\) contradicts convergence of the low norms and inverses to the value \(B_*\) at the limiting hit. The argument includes a hit at the terminal corner.

It follows that for all sufficiently accurate approximations the full compact lower rectangle is attained, with the uniform bounds at the fixed orders. Compactness gives the asserted exact solution. On overlaps the metric and Ricci coefficients are in the class of GC-001, and uniqueness there proves agreement. In (9) the free-data limits force all angular and mixed identities required by that proof. This completes the replacement of the rough local theorem. In particular none of the small dyadic constants in GC-010 was inferred by applying its delicate cancellation estimates to the smoothed, nonhomogeneous data. The first-hit argument applies these estimates to the **exact** limit only.

**Order bookkeeping.** For example take a desired final \(J\ge 600\) for \(k=300\), increasing \(J\) if a subsequent application needs more. Take \(M=8(J+100)\) for GC-010 and \(s=100(M+J+100)\) in §b. Request smooth-side and pure incoming bounds through \(M+J+50\) null derivatives with angular order \(M+J+50\) in the qualitative part of §c. The reserve of eight angular derivatives per null derivative plus ten in (10) and the losses in passing to the limit fit strictly within \(s\). Take at least \(2s+100\) usable data orders after all preliminary reductions, increasing the original hierarchy of SR before selecting the shape and smallness. This includes spare angular orders for the two face ODEs, their torsion and mixed constraints, all projections and changes of gauge. In GC-017 (12)–(18) use the flow estimates up to this larger **preassigned** order, making the fixed shape parameter sufficiently small there. All finite angular bounds in these steps are qualitative at the fixed seed unless explicitly stated to be uniform. No assertion of \(C^\infty\) regularity of an SR metric is involved.

**External dependencies left.** In addition to the actual interior construction and bounds specified in GC-017 §§a–c and GC-015, this proof uses only the smooth characteristic existence theorem checked in §a, standard local spacelike Cauchy theory with finite propagation and constraint propagation, and elementary Sobolev–Moser, ODE and compactness facts. The option of citing the smooth-sequence part of Luk–Rodnianski Theorem 3 gives a quantitative common initial collar but is unnecessary to the conclusion. One could instead start with an actual rough collar satisfying the qualitative regularity in §c, then use spacelike continuation away from the initial axes. Merely naming an angularly regular weak solution without verifying those trace and derivative properties would leave a hypothesis open. The smooth approximation proof above was chosen to remove that ambiguity.

