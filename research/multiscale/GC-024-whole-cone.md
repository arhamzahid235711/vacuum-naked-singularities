# GC-024. A full regular-vertex geometric RSR prescription on the original physical cut

**Scope.** This addresses the longer continuation in Theorem MS, UE-006 and MS-R4. Use the source versions and line numbers of GC-022. The word geometric is essential in this note. GC-022b gives a short impossibility proof for literal simultaneous satisfaction of all the printed arXiv data equations. Throughout, the incoming torsion constraint, frozen shear law and Raychaudhuri constraint are the ones forced by the vacuum junction in the normalizations of GC-022b–c. We keep the structural data prescriptions, the original physical cone, its earlier auxiliary problem, and the overlap and free extension of RSR §8. In particular we do not use (F). Our comparisons of entire marked data concern equality of the data of the reference, never equality at a positive repair scale.

There are distinct issues.

1. Given an interior, can one prescribe the original regular four-tuple on the **unchanged homothetic cuts**? The conformal answer below invokes the precise additional external compatibility propositions in SR. There is a second answer using the explicit nonconformal relaxation in RSR, without SR §18.
2. One can construct the whole marked cone **in advance**, including its actual pre-truncation, matching the specified corrected RSR characteristic prescription. This needs the near problem, not RSR's far spacetime theorem. The free extension in §8 must be fixed, and one can take one with the required regularity.
3. Theorem MS then supplies a far development if the other results in that theorem hold. For a second already existing RSR realization of this prescription the data agree exactly and MS-R4 applies as described below. A bare existential theorem cannot identify the free interval or recover a deleted pre-truncation. The assertions are not that any witness of the existential theorem has these data, that any witness is maximal in the collared class, or that the inconsistent simultaneous literal prescriptions have a solution.

## GC-024a. Conformal regular tuple without moving the cuts

Use GC-017f with GC-023 in place of the auxiliary SR conormal and axis inputs, choosing the plateau and cap margins there. This takes as additional external results **SR Propositions 18.1, 18.2 as stated** at SR lines 6101–04, 6178–82, for the specified divergence-free datum
\[
 z=\epsilon\beta(\theta)\partial_\phi,\qquad
 \beta(\theta)=\int_{\pi/2}^{\theta}a(x)\frac{dx}{\sin x}.
\]
Here \(\epsilon=d_\gamma\epsilon_{\rm SR}\), \(\gamma\) is a sufficiently small *fixed* shape parameter after the derivative orders, and \(d_\gamma\) is small enough for all the finite normalized estimates. Use their Definition at lines 5990–6002. The argument does not need the printed definition at line 6188 with constant upper integration limit. The provisions actually needed are those propositions' existence of a normalized axisymmetric seed and an angle-only near-identity map with the stated exact curl and conformal metric at the boundary. Axisymmetry of the seed follows by taking \(\hat\epsilon\downarrow0\) for the produced seeds in Proposition 18.2. One then uses SR Theorem 9.1(1),(4) and Theorem 16.1, including the quadratic estimate for \(C_0-2\) at lines 3250–52. No mode-one curl assertion of SR Theorem 9.1 is needed. All metrics and fields used in this paragraph are the traces of that same solution.

For clarity, the extra axial normalization step of GC-017f is important here. The transported raw rotation is a round conformal Killing field commuting with \(\epsilon\beta J+\nabla_q F\), \(J=\partial_\phi\), \(F=O_\gamma(\epsilon^2)\) by incoming Raychaudhuri. The linear map \(Z\mapsto\operatorname{curl}_q[Z,\beta J]\) is injective on the five-dimensional complement to \(J\) in the conformal Killing fields, by the polar cap and plateau tests in GC-017f. The curl of \([J,\nabla_qF]\) is zero. Absorb the \(O_\gamma(\epsilon^2)\) error against the lower bound \(c_\gamma\epsilon\) on the complement, giving exact axial invariance in the new chart. The remaining axial Möbius remapping removes the mode-one conformal logarithm. By GC-017 (7), the quadratic \(C_0\) estimate and the spherical curvature equation, all the regular-tuple norms hold with \(O_\gamma(\epsilon^2)\) and the azimuthal derivatives vanish. The boost changes the seed exactly to the same displayed form with \(a\circ\Theta_t\) and the allowed additive constant \(t=O_\gamma(\epsilon)\) inside the parentheses, with zero error \(z_{\rm RSR}\). Use strict margins for the cutoff so that the new plateau and caps still obey RSR lines 1518–30. These statements are for the fixed \(\gamma\), as in GC-017f.

The result is a literal RSR regular four-tuple in the sense of lines 1511–55 with \(W_0=1\) and \(\kappa=2P_0\). The chart map is \(F=\mathcal F_X\circ M_t\), mapping final angles to raw directions. It is independent of \(u,v\). Thus no null cuts have been moved. The proof of GC-017b–d runs in the chart before the boost, or in the raw chart with the same leading invariant profile. For example \(F^*B=\epsilon\beta J+O_\gamma(\epsilon^2)\) and \(F=\mathrm{Id}+O_\gamma(\epsilon)\) imply that very expansion in the raw chart by differentiation one extra order. The estimates are all finite-order tensorial statements, with the available angular reserve increased if needed.

**External status.** If invoking SR's compatibility assertions is allowed, this is a precise nonempty subclass with literal conformal tuple. The arXiv proof of the compatibility propositions has not been independently verified here. In particular a convergent subsequence of a compact iteration does not by itself give the same limit for its immediate predecessors (cf. SR lines 6128, 6154ff). We do not use that inference. The next option avoids those propositions.

## GC-024b. Exact axisymmetric smooth seed on the unchanged cuts without SR §18

There is a way to keep the actual cuts while using the express relaxation of RSR at line 1565, namely replacing \(\varphi\) by \(g_0-q\) in both smallness estimates. We give the entire geometric construction directly. We do not invoke the subsequent unproved suggestion in that remark that the auxiliary uniformization will preserve an exact specified round coexact field.

Use GC-020a–c, up to (14), and only the first two paragraphs of GC-020d, **stopping before the change of homothetic cuts**. This uses the mode-one zero projected curl in SR's construction for the symmetric seeds, at lines 4412, 4479, 4487–90, 5109–11 and 5127, as specified in GC-020a. It uses SR's normalized estimates uniformly for bounded normalized smooth inputs at each of a finite collection of preassigned orders. The finite-order, finite-step argument neither invokes a continuity assertion about the SR solution map nor takes a subsequential fixed point. No conclusion of SR §18 is used.

The individual conormal bounds (3) of GC-020 can also be obtained with the SR inputs of GC-023. Near \(x=0\) they follow from GC-023c and the equations for \(b',D',s',h'\), with \(D=2P\) in GC-020. Near the centre \(R=1+v\le1/2\), work with the unweighted round angular norm on coordinate components. The starting value and first \(v\) derivative bounds in GC-023b imply
\[
 l,\ h=O(E R^{1-a}),\quad b,P,s,A=O(E R^{-a}),\quad
 \eta,\bar\eta=O(E R^{1-a}),\quad
 Y+R q=O(E R^{2-a}),\quad \mu+2/R=O(E R^{-a}).
\]
Take losses initially smaller than \(a\). Here \(g=R^2(q+h)\), \(H=R^2 A\), \(C=2/R+s\), as in GC-020. Gauss gives \(\rho=O(E R^{-1-a})\) since the flat \(R^{-2}\) terms cancel. In the system of GC-023c, \(T=v\partial_v\) has \(v\) bounded away from zero here. Subtract the flat equations and multiply the \(\partial_v\) equations and the \(T\) equations divided by \(v\) by \(R\). The displayed bounds are preserved by \(R\partial_R\). For instance in \(T H\) the \(\eta\) gradient and \(C S_gb\) terms are \(O(E R^{1-a})\), and the remaining terms are \(O(E^2 R^{2-2a})\). In \(\partial_v\eta\) the largest possible terms are \(O(E R^{-a})\). In \(\partial_v s\) and \(\partial_v P\) they are \(O(E R^{-1-a})\). The \(b,l,g\) equations have the corresponding weights from their definitions. Repeated differentiation by \(R\partial_R\) preserves these estimates by the product rule and the positive powers \(R^{1-a}\) on relative perturbations, paying at most two angular orders per step. This proves the required centre-side bounds including the unscaled derivative rows of (3).

Thus in the conformal coordinates of GC-020c, at the required high finite order,
\[
 g_0=e^{2\varphi}q,\qquad \varphi=O_\gamma(\epsilon^2),\qquad
 B=p(t)\partial_t+H_b(t)\partial_\phi,\qquad t=-\cos\theta ,
\]
\[
 p(t)=\epsilon^2(1-t^2)(t-t_e)w(t),\qquad |t_e|\le C_\gamma\epsilon,\qquad
 w,1/w=O_\gamma(1),\quad w>0 .
\]
The leading expression for \(p\) is in GC-020d. We use (14) there with \(P_*\ge M_0+6\) fixed and as many derivatives as needed:
\[
 H_b=h_{\rm des}+O_\gamma(\epsilon^{P_*}),\qquad
 h_{\rm des}=\epsilon\beta(\theta(t))+\epsilon^{M_0+1}t .
\]
Let \(Q\) be the quadratic interpolant of \(H_b-h_{\rm des}\) at \(-1,t_e,1\) and let \(h_*=h_{\rm des}+Q\). Its three coefficients are \(O_\gamma(\epsilon^{P_*})\) by separation of the nodes. Define
\[
 \psi(0)=0,\qquad \psi'(t)=\frac{h_*(t)-H_b(t)}{p(t)},\qquad
                       \phi'=\phi+\psi(t).
\]
Division by the three simple zero factors, followed by division by \(\epsilon^2 w\), gives \(\psi=O_\gamma(\epsilon^{P_*-2})\) through the required order, with only a fixed finite derivative loss. This map and its inverse extend over the poles as rotations by an angle depending on the height. They preserve \(u,v,t\). In the new coordinates
\[
 B=p(t)\partial_t+h_*(t)\partial_{\phi'},\qquad
 g_0=e^{2\varphi}\left(\frac{dt^2}{1-t^2}+
             (1-t^2)(d\phi'-\psi'(t)dt)^2\right).
\]
The first component of \(B\) is \(\nabla_q f\) with \(df/dt=p/(1-t^2)\), normalized to have zero mean. The second is precisely the **smooth** field \(\epsilon\beta J+z_{\rm RSR}\), \(z_{\rm RSR}=(\epsilon^{M_0+1}t+Q)J\), divergence free, with \(H^{M_1}\) norm of the error at most \(\epsilon^{M_0}\) for small amplitude. The metric defect in the new round chart, \(f\), and \(\log W_0=0\) have all the required \(O_\gamma(\epsilon^2)\) bounds and vanish under the azimuthal Lie derivative. The incoming constraint is invariant under this reparametrization. The metric is allowed by the nonconformal alternative at RSR line 1565. We do not assert that this last displayed metric has the conformal form in the same chart.

This second option also gives a geometric matching construction on the unchanged cuts. In fact the leading form of \(B\) remains \(\epsilon\beta J+O_\gamma(\epsilon^2)\) in all the charts, and we may apply GC-017b–e and GC-018 directly. There is no use of a rough backwards characteristic extension or a change of foliation near the vertex. If no exact smooth RSR coexact field in any preferred chart is required, the single fixed pair in GC-017a suffices and the entire calibration paragraph can be omitted.

## GC-024c. Actual old sheet, collar and clocks

Write \(r=-u\), \(\rho=v/r\) for the old positive ratio and \(r_*=a_0^2\), \(a_0=\underline v\). The exterior auxiliary problem starts at \(u=-1\). On that initial sheet use \(W=v^\kappa\Omega=1\) and set, in the RSR chart,
\[
\begin{split}
 (\rho\partial_\rho+\mathscr L_{g_0,B}-2\kappa)H_*
   &=\nabla_0\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0-
                C_0 S_{g_0} B/4,\qquad H_*(a_0)=0,\\
 (\Omega^{-1}\hat\chi)_{AB}
   &=(H_*)_{C(A}(g_0^{-1})^{CD}\gamma_{B)D}.
\end{split}
\]
The last formula uses the actual symmetrization with factor \(1/2\); it is trace free for \(\gamma\). Start the area and metric equations at \(v=0\) with \(g_0,C_0\). On the incoming face use the homogeneous data from the common interior, including the geometric torsion equation of GC-028 (2). All these equations, the terminal condition, and the power and affine coordinates commute with every *fixed angle-only* diffeomorphism above. The old solution can therefore be built in the raw marking and read in the final chart.

Use GC-010, GC-017b–d, GC-018 at any prescribed finite order on
\[
    -1\le u<0,\qquad 0\le v\le a_0,\qquad v/r\le a_0^{-1}.
\]
For the estimates at the outermost regular endpoint one uses one-sided limits, or extends the initial data a little past \(v=a_0\) by the same regular equations. The choice \(a_0^{-1}\) is a fixed finite ratio after choosing \(a_0\), before decreasing \(\epsilon\). These are exactly the near ranges in the RSR proof at lines 2437–69, 2531, 3380 and 3660ff, up to regular endpoints. The estimates, including the \(C^1\) affine gluing, integrable second transverse derivative, high tangential regularity, nonflat cell and regular vertex, use the same actual interior on \(v<0\). For a separately specified geometric construction it suffices to have the structural profile in GC-016a (1) with the specified terminal value, prescribed \(W\), incoming homogeneity, local regularity and the common marked affine junction. They force this same right hand side and hence the identical old characteristic data, by GC-016a. Coincidence of the auxiliary solutions in that class follows from GC-001 on lower rectangles. In particular there is no assumption that mere values of the leading asymptotics determine a complete auxiliary solution.

The original physical cone is **\(u=-a_0^2=-r_*\)**, not \(u=-1\). This is the sheet at RSR lines 3733–36, 3757, 3773 and 4312–15. Put
\[
        U=u/r_*,\qquad V_R=v/r_*,\qquad g_{\rm new}=r_*^{-2}g_{\rm old}.
\]
On the auxiliary spatial face \(U+V_R=0,\ 0<V_R\le48\), one has \(r=v\le48a_0^2\) and \(\rho=1\). Choose \(a_0<1/100\), so \(48a_0^2<a_0/2\), with a fixed relative margin. This proves coverage including a two-sided regular scaled collar of every punctured annulus. Even on \(u=-r_*\) through \(V_R=48\), \(\rho\le48<a_0^{-1}\). The larger auxiliary spatial face is already inside the near problem. The far theorem is a separate issue concerning \(v/r\to\infty\) and the infinite outgoing end. In particular, a post-truncation existence statement with \(r\le r_*\) cannot by itself supply the auxiliary larger ball. In the physical earlier part one keeps \(-1\le U<0,\ U\le V_R\le -U\), with regular axis and homogeneous interior, just as in GC-017e.

Use \(\xi\) for the original marked direction at the regular vertex and \(F\) for the fixed map taking final angular labels to that marking. Until the shift change the old angular coordinates of the ray are \(F^{-1}\xi\). The affine variable with zero at the crossing of \(v=0\) is
\(z=\int_0^v\Omega^2(u,w,\theta)\,dw\).
At \(u=-r_*\) the marked vertex clock with zero at the vertex is
\[
 \Lambda_H(\xi)=r_*^{-1}\int_{-r_*}^0\Omega^2(-r_*,w,F^{-1}\xi)\,dw,\qquad
 \Lambda(\xi,v)=\Lambda_H(\xi)+r_*^{-1}z(-r_*,v,F^{-1}\xi).
\]
Here \(\Omega\to1\) at the axis and the Cartesian marking is \(C^1\) in the regular chart, by GC-027g, or GC-023 and GC-015. The velocity in the new metric is the normalized marked one, with no free additional boost. A power parameter \(v^{1-2\kappa}\) or \(v^{1-2\kappa}/(1-2\kappa)\) is neither of these clocks in general. In either reparametrization \(\Omega^2dv\) is invariant. The \(z\) used here is precisely SR lines 6426–29, 6495–6500 after identifying angular labels and the constant dilation.

Use the shift change with initial angles on \(u=-v\) from RSR lines 3677–3705. In the new angular labels \(\theta=\Theta_v(\xi)\) along \(u=-r_*\), throughout and after the overlap \(a_0/2\le v\le a_0\),
\[
 \partial_v\Theta_v(\xi)=b^{\rm out}(v,\Theta_v(\xi)),\qquad
 l(v,\xi)=\partial_v(r_*\Lambda)=\Omega^{2}(v,\Theta_v(\xi)).
\]
The affine generator is \(\Omega^{-2}(\partial_v+b^{\rm out})\) in old units. The nonaffinity coefficient is \(\omega=-\tfrac12\Omega^{-1}(\partial_v+b^{\rm out})\log\Omega\) in the conventions of RSR lines 498, 663, 4278. Retaining instead the different coefficient at line 3741 together with the same Raychaudhuri equation is incompatible with general varying lapse, as checked in GC-028d. The angle flow and inverse on this compact old overlap are \(O_\gamma(\epsilon)\) close to the identity in any prescribed finite mixed order by the regular estimates of GC-010 and GC-027h and the small fixed chart map. For the estimates through the endpoint one can extend a regular family a short way by a bounded finite-order extension at \(a_0\), or keep a slightly larger regular vacuum overlap.

## GC-024d. A fixed extension with exactly round *physical* terminal spheres in the shifted old coordinates

Here is an explicit option for the free interval in the construction at RSR lines 3771–79. Besides the usual regularity and positive limiting area slope, it makes every positive angular derivative in the estimate at line 3779 vanish on the tail, even when norms and contractions are read as round. The option works for general controlled compact overlaps; no axial simplification is needed.

Use the old units until the end of this construction. In marked directions write
\[
 \Theta_v^*\gamma^{\rm out}=R(v,\xi)^2 c(v,\xi),\qquad
       \det_q c=1,\qquad s=r_*\Lambda,\quad \partial_v s=l>0 .
\]
Thus \(R\) is the area radius **density per marked direction**, with background \(v+r_*\). In particular \(s\) is the old marked affine length. The affine constraint in the \(v\)-clock is
\[
 R_{vv}-(\partial_v\log l)R_v+
      \tfrac18\operatorname{tr}[(c^{-1}c_v)^2]R=0.                 \tag{3}
\]
This follows from \(\theta_s=2R_s/R,\ \hat\chi_s^{\ \#}=c^{-1}c_s/2\) and the null Raychaudhuri equation. All initial values used here are from the actual old overlap; in particular the initial \(R_v\) is fixed. All constants below may depend on the chosen \(a_0\) and derivative orders.

On \(a_0/2\le v\le a_0\) keep the exact \(c,l,\Theta_v\). Extend \(\log(q^{-1}c)\), \(\log l\) and the vector \(Y_v\) defined by \(\Theta_v(\xi)=\exp^q_\xi Y_v(\xi)\) using any bounded finite-order extension followed by a cutoff so they vanish on a neighborhood of \(v\ge1/2\), until the later changes below. The first logarithm is pointwise symmetric trace free; preserve this condition in the extension. All three have the stated high mixed-order \(O_\gamma(\epsilon)\) smallness by §c. Bounded extensions at a regular endpoint can be constructed as finite linear combinations of reflected and dilated copies, with coefficients matching derivatives by the nonsingular Vandermonde system, and cutoff at a fixed distance. Choose their order above every required order. These extensions give a positive lapse and a family of diffeomorphisms. Solve (3) through \(v_1=1/2\). The pair
\[
 R_1=R(v_1,\cdot),\quad A_1=R_v(v_1,\cdot)
\]
differs from \((v_1+r_*,1)\) by \(O_\gamma(\epsilon)\) in as many fixed angular orders as needed, by finite-interval ODE estimates with the given initial overlap values. At this step \(l=1,\ c=q,\ \Theta_{v_1}=\mathrm{Id}\) on a neighborhood of the cut.

To arrange the area slope in the final **raw** angle chart, take an integer \(m\) larger than all desired orders by a fixed reserve and \(m>3\). Vary a small mean-zero \(f\in H^{m+2}(q)\). Let
\[
 \Theta=\exp^q_\xi\nabla_q f(\xi),\qquad
 \Theta^*dA_q=J\,dA_q,\qquad c_\Theta=J^{-1}\Theta^*q .
\]
Here and below the exponential is the pointwise sphere exponential. \(J\) is positive and has mean one, since \(\Theta\) is an orientation-preserving diffeomorphism. Let \(\chi(v)\) be a fixed smooth step from zero near \(v\le v_1\) to one near \(v\ge1\). In this interval use
\[
 \Theta_v=\exp^q_\xi(\chi(v)\nabla_q f(\xi)),\quad
 c=q\exp\!\left[\chi(v)\log(q^{-1}c_\Theta)\right],\quad l=1.
\]
Use the same final angle and metric for \(v\ge1\). All expressions defining \(c,c_v,J\) depend smoothly on \(f\) from \(H^{m+2}\) to \(H^m\) by the Sobolev algebra property and the chain rule in smooth local charts. There is no composition with \(f\)-dependent reparametrizations in this step. The slope \(A=A(f;R_1,A_1)=R_v(1,\cdot)\) obtained by (3) is smooth into \(H^m\) by the Banach algebra ODE or its absolutely convergent finite-interval integral series. At \(f=0\) its derivative in \(f\) is zero because \(c_v=0\) there and the source is quadratic in \(c_v\).

Write \(\langle\cdot\rangle\) for the round mean. Solve
\[
               J-\frac{A^2}{\langle A^2\rangle}=0 .              \tag{4}
\]
This smooth map into \(H^m\) of mean zero vanishes at the flat data and \(f=0\). Its derivative in \(f\) there is \(\Delta_q\), an isomorphism on the mean-zero spaces. The ordinary Banach implicit function theorem yields \(\|f\|_{H^{m+2}}=O_\gamma(\epsilon)\), hence \(A=\alpha\sqrt J\), where the constant \(\alpha=\langle A^2\rangle^{1/2}=1+O_\gamma(\epsilon)>0\). This proof works with \(m\) arbitrarily large but fixed, and uses only the regular compact outgoing data. All solutions and derivatives invoked on the compact interval are true ordinary mixed derivatives, by (3), the finite-regularity extension, and the construction of \(\chi\).

Take \(\beta_0=r_*\), and let \(B_1=R(1)-A\). On \(v>1\) fix a smooth unit-integral bump \(h\) supported in \((5/4,7/4)\). Set
\[
             l=1+h(v)\frac{\beta_0\sqrt J-B_1}{A}.
\]
Its defect is \(O_\gamma(\epsilon)\), so it is positive. The conformal class is already constant on each generator in this interval. By (3), \(R_v/l=A\) there. Consequently for \(v\ge2\)
\[
            R=\sqrt J\,(\alpha v+\beta_0),\qquad
            \gamma^{\rm out}=(\alpha v+\beta_0)^2 q,\qquad
            \Omega=1,\quad b^{\rm out}=0 .                     \tag{5}
\]
In the first expression the functions are in the marked labels. The second expression is in the final shifted raw labels, since \(c_\Theta=J^{-1}\Theta^*q\). Using \(\beta_0=r_*\) makes the flat limiting construction exactly the background. In particular the correction does not require a non-small constant lapse bump. The entire calculation fixes free data as functions of the reference alone.

Define the raw shift and lapse throughout by \(b^{\rm out}=\partial_v\Theta_v\circ\Theta_v^{-1}\) and \(\Omega^2=l\circ\Theta_v^{-1}\). Recover \(\gamma^{\rm out}\) by pushing \(R^2 c\) forward. To present this **as free conformal data** choose a smooth positive scalar \(P(v)\), equal to one on the entire original overlap and \(\alpha v+\beta_0\) on \(v\ge2\), interpolating by a fixed logarithmic cutoff. Set \(\hat\gamma^{\rm out}=P^{-2}\gamma^{\rm out}\). This agrees with the old metric on the original overlap, and \(\hat\gamma^{\rm out}=q\) on the tail. Even though this description of the representative uses an already computed \(R\), it is fixed before solving any spacetime problem. Re-solving (3) with this representative gives exactly the same solution by uniqueness. Its scalar conformal multiplier in RSR is \(P\).

On the compact old interval all fields and their derivatives to any preassigned finite order are controlled, and the angular derivatives of the defects from angle-independent multiples of the round background are \(O_\gamma(\epsilon)\). This follows first from the marked estimates and then by differentiating \(\Theta_v^{-1}\) and the pushforward, with the order reserve. The same bounds hold for \(\operatorname{tr}\chi,\hat\chi,\alpha_{\mathrm{Weyl}}\) by the metric evolution and shear transport identities, costing at most two further \(v\) derivatives. Thus the positive angular derivative estimates at RSR lines 3775 and 3779 hold for this particular construction on the compact interval, even with the extra \(v^{2j}\) factors. On \(v\ge2\) every differentiated term there vanishes exactly by (5), since \(\hat\chi,\alpha_{\mathrm{Weyl}}\) vanish and the expansion is \(2\alpha/(\alpha v+\beta_0)\). A different display, RSR line 3753, includes a global zeroth-order \(L^2\) bound for the *full* metric and lapse. It cannot hold if read as full physical area and physical contraction (even the constant lapse has unbounded norm), or if read as round area and round contraction of the full growing physical metric. We use the bounded normalized components or simply each finite interval for ordinary local existence, never such a global unweighted condition.

Finally return to the marked variables. With \(s=v+r_*d(\xi)\) on the tail one has \(\Lambda=v/r_*+d(\xi)\), \(d=1+O_\gamma(\epsilon)\) for fixed \(a_0\). In the dilated metric,
\[
 c_\infty=J^{-1}\Theta^*q,\qquad
 \phi=R/r_*=A\Lambda+B,\qquad A=\alpha\sqrt J,\quad
 B=A\big(\beta_0/(\alpha r_*)-d\big).
\]
Generally \(c_\infty\ne q\) and the marked slope \(A\) is not a constant. This is compatible with the longer variant. On the regular marked interval beginning in the old crossing collar and extending through \(L_b+2\), e.g. \(L_b=3/r_*+4\), the clock is strictly increasing and its deviation from \(v/r_*+1\) is small through all required finite orders. On the compact interval the estimates follow by differentiating \(s(v,\xi)\), its inverse and the metric. On the tail use the last displays directly. Hence \(c-q\) in \(C^{87}\) and \(\phi-\Lambda\) in \(C^{86}\) are small there, \(c\) is constant along each generator for \(\Lambda\ge L_b\), and the slope is positive. This verifies the UE-006 longer-profile data with the true marked directions, with no use of the far spacetime theorem.

## GC-024e. Equality of the whole marked data, and the precise comparison with a second realization

Select the interior and fixed charts in GC-027f or GC-027i, or use the supplied interior of GC-023, the auxiliary old problem in §c, and the free data in §d, all before any approximation. This defines an actual geometric matching prescription with the same old cone and pre-truncation, and satisfies the earlier source requirements in Part I of the MS manuscript by GC-010, GC-011, GC-015, GC-017b–e, GC-018 and GC-023. The only invocation of §e of GC-017 is through the true crossing germ and its normalization. Its short continuation and (F) are not retained. The earlier piece is the **same vacuum spacetime** from the homogeneous interior, through the common affine junction and up to the spatial face. In particular the crossing has a two-sided vacuum neighborhood using the actual regular auxiliary solution. The free choice (5) is one admissible late end, with its specific generator labels and affine parameter. Any other controlled choice of the shifted raw data satisfying the longer variant can replace §d if fixed and verified separately.

Now suppose there is a second geometric RSR realization obtained with the same interior, identification, structural earlier prescription and the very same chosen \((\hat\gamma^{\rm out},\Omega,b^{\rm out})\). The earlier equality is immediate if that auxiliary solution itself is used, or follows as in §c under the weaker structural profile and regularity assumptions there. In particular the two initial values of \(R,R_v\) at the regular overlap coincide. The shift and lapse ODEs give identical \(\Theta_v,\Lambda\) for every \(v\) and every generator. The determinant-normalized \(c\) is then identical, since the normalized conformal class is fixed by \(\Theta_v^*\hat\gamma^{\rm out}\). Uniqueness of (3) gives identical \(R\) on every finite interval and hence on the entire sheet. Relabeling the old angles by the common fixed \(F\) and using the original Cartesian vertex normalization on both sides gives equality as marked affine tensors for all \(\xi,\Lambda\), including the vertex and the singular cut. Angular derivatives of the clock do not affect pullbacks of the intrinsic metric because its radical is the generator. In particular this is an identity of the *whole* marked data and labels, not just of asymptotic invariants.

For MS-R4 assume the second realization has the classical positive-\(v\) double-null product, with at least \(C^8\) metric in compatible \(C^9\) charts to every finite point of the later mixed data surface. These are regular \(v>0\) regions since the spatial puncture is omitted. The original positive-side regularity statement in RSR's Theorem 1 gives this with sufficiently large order, provided one is using its actual geometric product. The shifted overlap and its inverse and the two clock ODEs give the \(C^7\) marking with full rank up to finite points there. The two-sided spatial neighborhoods up to the crossing already lie in the auxiliary solution. The later finite part of the cone lies on \(u=-r_*\). The open later portion is
\[
             -r_*<u<0,\qquad v>-u .
\]
If a power coordinate \(\dot v\) is used then \(v\) here is its monotone inverse. For any \(p\) there, every past-directed causal segment staying in that portion obeys
\[
        -r_*\le u\le u_p<0,\qquad
                0<-u_p\le -u\le v\le v_p.
\]
Both \(u\) and \(v\) are nonincreasing. On the compact product with these bounds all coordinate transition and inverse sphere metric norms are bounded. The angular speed is bounded by \(C_p(|\dot u|+|\dot v|)\) by the double-null causal inequality, including either shift. Thus there is a unique limit for every past-inextendible curve in the attached compact rectangle. An interior endpoint permits continuation. The only remaining endpoints are the spatial face \(v=-u\), the outgoing sheet \(u=-r_*\), or their common corner. The bounds exclude the puncture, future \(u=0\), infinite \(v\), the axis, and the old singular edge \(v=0\). This verifies the full causal condition of MS-R4, not just the case of generators.

MS-R4 then yields the stated inclusion over the earlier piece. Surjectivity by that argument requires maximality in the specified collared class. No implication of such maximality from the named existence theorem is asserted here. Independently the longer MS construction, if accepted, supplies its own extension-maximal development of the fixed prescription. The distinction between these two statements remains even if no old double-null coordinates are constructed on the latter. In particular the direct construction of the earlier geometry and whole prescribed data uses neither global RSR far propagation nor the physically impossible literal simultaneous data coefficients of GC-022b.

