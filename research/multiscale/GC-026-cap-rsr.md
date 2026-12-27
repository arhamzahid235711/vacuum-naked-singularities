# GC-026. True vertex cuts, global optical sheets and nakedness for the intrinsic cap

**Purpose.** This is an independent supplement to the proposed intrinsic alternative to X-SR. It is conditional on the cap, uniqueness, homogeneous gauge and future existence steps specified below. It compares the resulting geometric spacetimes with the *conclusions* of the named RSR/SR theorems, including their actual double-null charts. It is not an invocation of an unspecified existential witness and it does not claim equality of the unverified numerical prescriptions in the arXiv proofs. The old fixed \(u=-a_0^2\) of GC-024 and the vertex cone in this alternative are not presumed equal. This distinction is needed even at zero repair scale.

Use GC-025 with the stated smallness hierarchy. Work in units in which \(r_*=a_0^2\) has been dilated to one. Write \(\epsilon\) for the GC-025 amplitude and \(e=o(1)\) for fixed-order scaled smallness, which may be a smaller positive power of \(\epsilon\). Constants at fixed orders may depend on the fixed \(\gamma,a_0\). The conclusions use sufficiently many preassigned derivatives, with the same finite-order reserve as the MS estimates. Our source checks use arXiv:1912.08478v2 lines 181–233 and arXiv:2204.09891 lines 194–262, with the local TeX files of GC-022.

## GC-026a. Inputs, symmetry and the launch

Assume the following outputs of the other steps.

1. The actual GC-025 exterior in the original \((U,V_R,\theta)\) marking includes the pre-truncation and the spatial collar. Its front is \(V_R=0,\ r=-U>0\), and the power variable \(Y=V_R^{1-2\kappa}/(1-2\kappa)\) gives the lapse \(r^\kappa\) there. Use the high-order tangential and one-sided regularity in GC-018 and GC-017d. The reversed affine coordinates along the exterior are \(v=r,\ u=-\int_0^{V_R}\Omega^2\,dV_R\). On the spatial face \(V_R=r=|\mathbf X|/2\).
2. A regular timelike cap is obtained in these reversed affine coordinates on \(u>0\) and Cartesian coordinates at its centre. Its \(C^1\) junction is with the actual GC-025 exterior in the *same marking*, with \(C^{1,s}\) regularity in \(u\) with sufficiently many tangential derivatives up to the front for some \(s>0\). Assume classical high finite regularity off the front, scaled smallness, regular core and conormal frame bounds from the corresponding MS-2 and comparison arguments. Assume genuine self-similarity of the cap, where \(K=v\partial_v+u\partial_u\) in the reversed affine chart, and \(K\) is the Euler field in a homogeneous Cartesian chart with timelike coordinate \(T>0\). The homogeneous patch near the missing point is extended to all positive scales by dilation. For the literal wave-chart assertion of SR Theorem 1.1 use also the homogeneous wave coordinates and smooth core of the cap construction.
3. The true vertex cone is launched at the centre orbit \(p(\rho)\), corresponding in the signed temporal coordinates to \((\tau,\mathbf X)=(-2\rho,0)\). Take the orthonormal tetrad by homothetic transport with future unit tangent to that orbit. A small fixed homogeneous spatial displacement of the orbit is equally possible with a corresponding recentering near the axis. Use the actual outgoing family through the regular core, the annular transverse geodesic equations and the regular collar, as in the intrinsic UE-005. Its fixed-scale bounds and conclusions used here are detailed below. For the reference take \(\rho=1\). A choice of complete controlled extension and the solution of MS-R1 from these data give the later region. The optical proof below uses just the negative-\(u\) regular side of the future limit and its individual conormal estimates, not a global far double-null theorem.

We use the axial symmetry of the cap and its centre. There are two ways to ensure it. The original admissible seeds of GC-025, the full characteristic constraints and the frozen solution are invariant under axial rotations and under \((t,\phi)\mapsto(-t,-\phi)\) in the angular notation of GC-025. The latter sends both \(p(t)\partial_t\) and \(\beta(t)J\) to themselves by oddness. Uniqueness on the exterior gives these isometries and equivariance of the scale data. The interior uniqueness argument from the common traces permits the same symmetries to be transported to the cap. Alternatively impose them directly on the approximations. In UE-001 the ball and cutoffs can be radial, convolution uses a radial mollifier, and the Euclidean inverse and correction operator commute with proper rotations. Contraction then preserves these exact symmetries. Vacuum uniqueness and equivariant coordinate and frame choices retain them through the limit. The centre orbit is the symmetry-fixed curve in the homogeneous Cartesian construction. Only the continuous axial subgroup is needed below for the mass estimate. One may instead use the linear \(e=O_\gamma(\epsilon)\) improvement of GC-022d and UE-002 if that refinement has been established.

Here are the launch properties in detail. Up to the annular overlap one uses regular scaled geodesic stability and the Jacobi equation in the Cartesian cap. Then at fixed \(u/\rho\) near \(0.16\), and through the front down to a regular negative cut, UE-005 (M2) with initial data at this regular cap exit yields
\[
  v/\rho=1+O(e),\qquad \omega=\xi+O(e),\qquad
  \lambda/\rho=1-u/\rho+O(e),\qquad d\lambda/du=-1+O(e) .        \tag{1}
\]
Here \(\xi\) is the marked initial direction, and \(\lambda\) is affine with initial derivative the prescribed unit-time null vector. The estimates include high derivatives in \(\xi\) and, in common shell units, in \(\rho\) at fixed \(u\). This follows by using the same ODE for a compact range of \(\rho\) around the shell scale, with one common fixed initial \(u\) in the regular overlap. Coefficient derivatives in \(v,\theta\) are integrable in \(u\) by (M1); differentiating in initial data never differentiates the singular independent variable. The initial values and their derivatives with respect to \(\rho\) at this cut follow by the implicit function theorem. In particular the maps \((\rho,\xi)\mapsto(v,\omega)\) at fixed \(u\) are close to the model in scaled \(C^1\), hence locally invertible on this band. No high fixed-affine differentiation at a moving crossing is required. On the rest of the way to the spatial cut and a small open collar of it use regular ODE stability. In particular the crossing spheres have \(V_R=\rho(1+O(e))\) with all required derivatives in the same scaled units. The uniform exterior width follows from the auxiliary region of GC-025, not from the true marked cone alone.

The geodesic maps through the front in fact have \(C^{2,s}\) dependence on the transverse parameter with high tangential derivatives, if needed at fixed seed after a derivative reserve. The Christoffels of the joined metric are \(C^{0,s}\) in \(u\) with these tangential derivatives. In (M2) the dependent variables \(X,P,\lambda,\lambda'\) are then \(C^{1,s}\) in \(u\) by the equation; the coordinate functions \(X,\lambda\) gain another derivative. Differentiating (M2) in \(\rho,\xi\) gives the same conclusion. The affine inverse with respect to \(\lambda\) has the analogous regularity since the speed is separated from zero. This stronger assertion requires the joined regularity, independently of the integrable bounds in (M1).

At the front, homothety of the cap maps every such true cut to every other true cut, and \(d_\xi\omega\) is invertible by (1). Use the old front angle \(\theta=\omega|_{u=0}\) to label the rays. Thus on all these cuts
\[
                   r=\rho\, e^{\delta(\theta)},\qquad
                \|\delta\|_{C^m}=O(e),\qquad J\delta=0 ,          \tag{2}
\]
where \(J=\partial_\phi\). The same function \(\delta\) works for all \(\rho\), and it is axial by invariance of the unmarked emitted sphere under the axial isometries. This conclusion does not require the angular direction map of the tetrad itself to be the identity. We keep the latter map for the physical marking.

The outgoing family in the homothetic cap foliates its open noncentral part. This can be seen by the regular near-axis inverse estimates in intrinsic UE-005 and the just established annular ones. For example at fixed homogeneous Cartesian time \(T\), use \(Z=(\lambda/\rho)\xi\). Near the axis the scaled map to \(\mathbf Y/T\) equals \(Z/(2-|Z|)\) plus an \(O(e)\)-Lipschitz error for \(|Z|\le0.87\), after recentering, by integration of the scaled position and first variation bounds. At \(Z=0\) use the Lipschitz estimates by continuity. The model is expanding with smallest singular value \(\ge1/2\) and symmetric differential, so its difference quotient has that same lower bound. This proves injectivity and coverage through \(|\mathbf Y|/T\le0.75\) for small \(e\), by the boundary margin and degree. On the annulus each fixed \(u\) uses the map following (1) with the same near-identity difference estimate in a product atlas. Any two candidate labels there are close to the same model label and belong to a common uniform local inverse chart; degree or the local inverse with uniform margins gives coverage. The two descriptions have a common regular overlap near \(u/v=0.15\), where both inverses recover the same launched rays by geodesic uniqueness. Thus \(U'=-\rho\) is a genuine outgoing optical label in the cap. The paired null generator is fixed by \(g(\partial_{U'},L_{\rm aff})=-2\), which need not be the vertex-normalized affine velocity. Both velocities are positive multiples of each other constant on each generator. We calculate the actual power gauge next.

## GC-026b. The new optical cut, affine normalization, shear and mass

The frames here are in physical time orientation. On \(H\) let \(D_{\rm in}=\partial_U+(B/r)\partial_\theta\), \(E_A=\partial_{\theta^A}|_r\). Write \(M_A{}^C=\delta_A^C+\delta_A B^C\), where in this formula \(\delta_A=\partial_A\delta\), and
\[
 h=1+B\delta,\qquad j=e^\delta/h .
\]
The determinant of \(M\) is \(h>0\). At the true cut \(\rho=-U'\),
\[
 E'_A=E_A-r\delta_A\partial_U
       =M_A{}^C E_C-r\delta_A D_{\rm in},\qquad
 D'_{\rm in}=jD_{\rm in},\qquad B'=B/h,\qquad
 (g'_0)_{AB}=e^{2\delta}M_A{}^C M_B{}^D q_{CD}.                \tag{3}
\]
In fact \(D_{\rm in}\rho=-e^{-\delta}h\) and the generator with \(D'_{\rm in}U'=1\) has shift \(B'/\rho\). In particular \(\gamma'=\rho^2g'_0\). Old angles are used on \(H\) for all \(\rho\) and extended along the true outgoing rays.

Keep the incoming optical parameter \(Y=V_R^{1-2\kappa}/(1-2\kappa)\) in the exterior. Locally near \(H\), write the true outgoing sheets as graphs \(U=G(U',Y,\theta)\) in the old power-gauge chart. The null equation in the old metric is
\[
   G_Y=-\frac{\Omega_{\rm pow}^2\,|d_\theta G|_\gamma^2}
                       {1-b\cdot d_\theta G},\qquad
   G(U',0,\theta)=U'e^{\delta(\theta)} .                         \tag{4}
\]
The denominator at zero is \(h\). Every fixed compact interval of \(U'<0\) admits a uniform local strip for this equation. This follows from the ordinary Hamilton characteristics on the sphere since the coefficients, their first \(Y\)-derivatives and the required \(U,\theta\) derivatives are continuous up to \(Y=0\) with Hölder bounds in that variable. One may use GC-018c and its differentiated equations here, or the derivative estimates immediately below. The initial angular projection has identity derivative and the characteristic flow remains invertible on a short strip. The generator of the resulting graph agrees with the true ray: the tangent at \(H\) is the unique transverse future null direction orthogonal to the same cut. The corresponding transverse geodesic initial value problem is unique by (M2) with \(u\) as independent variable. This avoids any general uniqueness assertion for geodesics of a \(C^{1,s}\) Lorentzian metric. The angular relabeling \(\theta=\theta(U',Y,\theta')\) to constant labels along those rays is the same characteristic flow. It is the identity at zero. Using
\(g^{-1}(dU',dY)=-(1-b\cdot d_\theta G)/(2\Omega_{\rm pow}^2G_{U'})\)
now gives exactly
\[
 \Omega_{\rm pow}'{}^2\big|_H
       = \rho^{2\kappa} W_0'{}^2,\qquad
 W_0'{}^2=\frac{e^{(1+2\kappa)\delta}}{1+B\delta}.
                                                                  \tag{5}
\]
Thus the power weight is the original positive \(\kappa\), and no angle-dependent change of the incoming power clock is required. In particular it is generally wrong to keep \(W_0'=1\) on the true cuts. The angular-covariant shift is \(\rho\,g'_0(B',\cdot)=U'\widetilde b\) with \(\widetilde b=-g'_0(B',\cdot)\), giving the sign in RSR line 219.

For precision on the old chart regularity, on compact \(r>0\) intervals put \(m=\Omega_{\rm pow}^2\), \(D_{\rm in}=\partial_U+b\) off the front. The GC-010 equations and the positive-power trace in GC-017d give \(C,H\) and all needed \(U,\theta\) tangential derivatives their boundary values plus \(O_\epsilon(Y^{s_0})\) with one logarithmic \(Y\) derivative of the error of that order, for \(s_0=\epsilon^2/16\), after a finite reserve. The other regular fields have the larger power margin in GC-010 (24)–(25). In particular \(\partial_Y\gamma=2m\Omega_{\rm old}^{-1}\chi\) in the original coordinate normalization and \(\partial_Yb=-4m\zeta^\sharp\). The equation for \(\partial_Y P\) by Gauss uses only \(K,\mu,C,\widehat Y\cdot H,\eta,\bar\eta\) and lapse factors regular in the power normalization. Hence \(\partial_Y P\) and \(\partial_Y b\) have the same trace and logarithmic increment bounds. For \(\partial_Y\log\Omega_{\rm pow}\) differentiate \(D_{\rm in}\log\Omega_{\rm pow}=-2P/r\) at fixed \(Y\), obtaining
\[
 D_{\rm in}\partial_Y\log\Omega_{\rm pow}
        =-2\partial_Y P/r-(\partial_Y b)\cdot d_\theta\log\Omega_{\rm pow}.
\]
Its initial value is zero at old \(u=-1\) in undilated units. Integrate along \(U\) on compact intervals back to that initial cut. All coefficients and the sources have the indicated tangential and logarithmic increment bounds, and the same bounds follow for this solution by the differentiated transport. Growth over the finite interval is allowed to depend on the compact set and seed. If a function and its logarithmic derivative after subtraction of its trace are \(O_\epsilon(Y^{s_0})\), integration of the ordinary derivative gives \(C^{0,s_0}\) to the endpoint. This proves the needed old power-gauge \(C^{1,s_0}_Y C^{N+3}_{U,\theta}\) bounds. Rescaling the \(Y\) units by a constant does not affect the assertion. In (4) use the ordinary Hamilton flow and its first \(Y\) equation: since the right side has these same first \(Y\) bounds and many tangential derivatives, the graph and angular map are \(C^{2,s_0}_Y\) with the needed tangential reserve. The transformed metric therefore has \(C^{1,s_0}_Y C^N_{U',\theta'}\). The power exponent here can be replaced by any smaller fixed numerical multiple of \(\epsilon^2\), independently of the finite order by the order choices in GC-017c. Away from the front the estimates mean local regularity. The literal global supremum of an unscaled growing physical angular metric on an infinite end is not intended.

Here is the affine matching scale on the interior. Let \(L_{\rm mark}\) be the outgoing affine derivative in the actual tetrad normalization. Along the outgoing generator the quantity \(-g(L_{\rm mark},\partial_{U'})/2\) in ray coordinates is constant: differentiate using the affine geodesic equation and the variation field \(\partial_{U'}\), which commutes with \(\partial_\lambda\). At the vertex this constant is \(-g(L_{\rm mark},\partial_{U'}p)/2>0\). We use \(T\) tangent to the centre orbit, so it is the same for all directions, and homothety makes it independent of \(U'\). In the flat normalization it is one, and in general it is \(1+O(e)\). If an alternative tetrad is used keep the corresponding smooth positive factor as a function of angle. The affine coordinate \(z'\) with \(g_{U'z'}=-2\) and zero at \(H\) is precisely this constant times \(\lambda-\lambda_H\). In a double-null chart \(z'=\int_0^{V'}\Omega'^2\,dV'\) on the inside, and on the outside \(z'=\int_0^Y\Omega_{\rm pow}'{}^2\,dY\). This follows by differentiation along each ray and the same fixed pairing, not by presuming the two incoming coordinates have equal derivatives. The transverse affine ray parametrization has \(C^{2,s}\) regularity across \(H\) with the needed tangential derivatives by §a. In particular it gives a common joined metric of the stated class. Homothety of the inside gives \(K=U'\partial_{U'}+z'\partial_{z'}\) there.

For the shear and mass one must account for the change of cut. In the following formulas \(Y_0\) and \(Y'_0\) are the normalized endomorphisms of the incoming form, \(D=\operatorname{div}_q B\), \(D'=\operatorname{div}_{g'_0} B'\), and \(P'_0\) is normalized with \(\rho\). The unprimed boundary equations give
\[
 \nabla_{E_A}D_{\rm in}=r^{-1}(Y_0)_A{}^C E_C+(\eta_0)_A D_{\rm in},
       \qquad \nabla_{D_{\rm in}}D_{\rm in}
                            =-2\kappa D_{\rm in}/r .
\]
For example pairing the first expression with \(\partial_Y\) gives \(-\partial_A m+\gamma_{AB}\partial_Y b^B/2=-2m(\eta_0)_A\). Substitute (3), retaining the \(D_{\rm in}\) component of \(E_A'\). The exact answer is
\[
\begin{split}
 Y'_0&=h^{-1} M Y_0 M^{-1},\qquad
        D'=(D+2B\delta)/h,\qquad
 |\widehat Y'_0|_{g'_0}=h^{-1}|\widehat Y_0|_q,\\
 \eta'_0&=M\eta_0-d\log h+2\kappa\,d\delta
                          +M(Y_0+\mathrm{Id})M^{-1}d\delta,\\
       2P'_0&=\kappa-B'\log W'_0 .
\end{split}                                                        \tag{6}
\]
Matrices here act on covector components with the first lower index as row. In the torsion formula the derivative of \(j\) contributes \(d\delta-d\log h\), and the pure identity in \(Y_0\) cancels the undifferentiated flat \(d\delta\) term. This cancellation is useful if the scaled cap smallness is only a fractional power of the seed amplitude.

By axiality \(B\delta=p\delta_t=O_\gamma(\epsilon^2 e)\) in regular angular norms, since the meridional field has that small coefficient bound and \(J\delta=0\). Thus \(D'=O_\gamma(\epsilon^2)\), \(\eta'_0=O_\gamma(\epsilon)\), \(P'_0=\kappa/2+O_\gamma(\epsilon^2 e)\), and \(K_{g'_0}=1+O_\gamma(e)\). All these bounds admit the needed derivatives with reserve. The normalized outgoing expansion \(C'_0\) is homogeneous on \(H\): it is determined by the affine first transverse jet of the homogeneous cap and the common marked pairing. Its incoming transport is the geometric equation of GC-010 (2) with primes. The inverse in GC-025b applied to \(C'_0-2\) gives \(C'_0=2+O_\gamma(e+\epsilon)\) without using any uniform estimate of the conjugate shear at the front. Alternatively one can read this trace from the actual transformation of the null frame. Integrating the expansion equation, using Gauss–Bonnet and \(\int B'C'_0=-\int D'C'_0\), yields
\[
 \int(-\check\rho')\,dA'_0
   =2\int P'_0 C'_0\,dA'_0+\int|\eta'_0|^2\,dA'_0
                       +\tfrac14\int(C'_0-2)D'\,dA'_0
   =8\pi\kappa+\int|\eta'_0|^2\,dA'_0
                         +O_\gamma(\epsilon^2(e+\epsilon)).
                                                                  \tag{7}
\]
Here \(\check\rho'=-K_{g'_0}-C'_0\mu'_0/4\), \(\mu'_0=-2+D'\), and \(\int D'=0\). The ratio of Hawking mass to area radius equals the first integral in (7) divided by \(8\pi\). This proves both bounds of the required order \(\epsilon^2\) on the *actual* true cuts, uniformly in \(\rho\). If using \(e=O_\gamma(\epsilon)\) in place of axiality, the same argument uses \(D'=O_\gamma(\epsilon^2)\) and \(\int B'\log W'_0=-\int D'\log W'_0\) to estimate the integral of \(P'_0\), which suffices.

Finally the norm of the incoming trace-free form in the generator normalization is exactly \(|\widehat Y'_0|_{g'_0}/\rho\); the unhalved Lie derivative convention multiplies it by two. On the plateau it is \((1+o(1))\epsilon/(\sqrt2\rho)\), and everywhere at most \(C\epsilon/\rho\). The comparison function in SR line 225 or RSR line 231 may be chosen to be \(\sqrt2|\widehat Y'_0|_{g'_0}/\epsilon\) or a fixed multiple of it. It need not vanish identically on the polar caps of the seed function \(a\). Its sublevel set below \(1/2\) is contained in two caps of round area \(O(\gamma^2)\) in the old front labels. A fixed near-identity angular relabeling, such as the true vertex directions, preserves the required weaker \(O(\gamma)\) area bound. This verifies the positivity, sign and scaling claims without identifying the two sets of cuts.

## GC-026c. A global graph lemma in the parallel affine gauge

The double-null product in the RSR theorem does not follow just from the existence of a future limit with one optical variable. Here is a direct construction of the other one. It also applies with the opposite sign on the homothetic cap. Use the MS-2 normalization
\[
  N=\partial_u,\quad L=\partial_v+b^A\partial_A+a\partial_u,\qquad
  e_i=E_i^A\partial_A+c_i\partial_u,\quad
             g(N,L)=-2,\quad g(e_i,e_j)=\delta_{ij}.
\]
The normalizations imply \(g^{-1}=-\tfrac12(N\otimes L+L\otimes N)+\sum_i e_i\otimes e_i\). The front is \(u=0\). Work on either the central future side \(-1-O(e)\le u/v<0\) or the reversed cap \(0<u/v\le0.19\), away from the centre. The outgoing coordinate to be constructed in this lemma has level sets transversal to \(N\). Put \(w=|u|/v\). The equation for a graph \(u=F(v,\omega)\) of fixed sign is exactly
\[
           F_v=a-b\cdot dF-|c-E\,dF|^2
                           \quad\hbox{at }u=F.                  \tag{8}
\]
Angular derivatives in this equation are at fixed \(v\). No transverse derivative is taken at an unknown singular point. Set \(v_i>0\) for a regular launching section, \(s=\log(v/v_i)\), \(\psi=\log(|F|/v_i)\), \(p=d_\omega\psi\), \(\varsigma=\operatorname{sgn}F\). Evaluate
\[
  A=va/u,\quad B=vb,\quad C=vc/u,\quad D=vE
\]
at \(u=F=\varsigma v_i e^\psi\). In this section the symbols \(A,B,C,D\) are frame coefficients, unrelated to the original boundary data. Then
\[
   \psi_s=\mathscr H(s,\omega,\psi,p)
         =A-B\cdot p-\varsigma w|C-Dp|^2,\qquad w=e^{\psi-s}.
                                                                  \tag{9}
\]
The coefficient \(D\) is uniformly bounded; the positive-cap launches are made at \(w\simeq1/6\), safely separated from the axis.

Here are the coefficient bounds needed, with two angular or logarithmic derivatives and a reserve. The lower conormal estimates in GC-013a give \(A,B,C=O(e),\ D=O(1)\), with these derivatives, on the indicated ranges. One also has
\[
          \partial_\psi^j(A,B)=O(e w^{2/3})\qquad (j=1,2)       \tag{10}
\]
including angular derivatives. Indeed \(\partial_\psi=uN\) on these coefficients and, by (G2)–(G3),
\[
       Na=-h_L+2h_i c_i,\qquad Nb=2h_i E_i,\qquad
       Nh_L=-R_{LNNL}/2+2|h|^2 .
\]
In shell units \(Nh_L=O(e(1+w^{-1/3}))\) since the curvature term uses only index two, and \(Nh_i\) uses at most index one with the same bound. These estimates include the requisite low angular derivatives. Also \(Nc_i=-h_i-n_{ij}c_j\), \(NE_i=-n_{ij}E_j\), with \(n\) bounded by \(C(1+ew^{-1/6})\). Hence \(N^2a=O(e(1+w^{-1/3}))\) in shell units. The identity \(a(0)=0\) gives \(Na-a/u=O(e w^{2/3})\) by integration in \(u\), and \(uN(Na-a/u)\) has the same bound. For \(B\) use \(Nb\) and its derivative directly. This proves (10), uniformly in scale; in the regular spatial collar the same inequalities follow by ordinary estimates since \(w\) is separated from zero. The gain in (10) prevents a nonintegrable quadratic source in the angular Hessian equation.

Suppose at \(s=0\) one has \(0<c_0\le w_i\le c_1\) fixed and \(|p|+|\nabla p|\le C_0e\) on the whole sphere, with enough smoothness on this regular section. Take \(c_1<0.18\) on the positive cap and \(c_1<1\) on the central future launch. The graph remains classical at all finite times for which the indicated background domain is available. More precisely along its angular characteristics, using \(R=|p|+|\nabla p|\) in the round metric,
\[
   w_i e^{-(1+C e)s}\le w(s)\le w_i e^{-(1-C e)s},\qquad
                R(s)\le C e\,e^{s/32}.                           \tag{11}
\]
The constants may depend on the launch margins and fixed norms.

To prove this, write \(\mathcal D_s=\partial_s-\mathscr H_p\cdot\nabla\), using the round connection also to take horizontal derivatives \(\mathscr H_\omega\) at fixed parallel-transported \(p\). The local equation by characteristics gives
\[
 \mathcal D_s\log w=-1+A-\varsigma w(|C|^2-|Dp|^2),\qquad
 \mathcal D_s p=\mathscr H_\omega+\mathscr H_\psi p.
\]
The first equation uses \(\mathscr H-\mathscr H_p p\), which has no linear angular velocity term. Differentiating the second one once gives, with \(Q=\nabla p\), terms bounded by a constant times
\[
 \begin{split}
  &|\mathscr H_{\omega\omega}|+|\mathscr H_{\omega\psi}||p|
     +|\mathscr H_{\omega p}||Q|+
      |\mathscr H_{\psi\psi}||p|^2+|\mathscr H_{\psi p}||p||Q|
     +|\mathscr H_\psi||Q|\\
  &\hspace{4em} +|\mathscr H_{pp}||Q|^2
      +|\mathrm{Rm}_q|\,|\mathscr H_p||p| .
 \end{split}
\]
The two occurrences of mixed derivatives from the commutator and the differentiated source are included in the constant. This formula follows by inserting \(\nabla_\omega\mathscr H_p=\mathscr H_{p\omega}+\mathscr H_{p\psi}p+\mathscr H_{pp}Q\) in the transport commutator. By (9)–(10) the resulting upper derivative of \(R\) along a characteristic satisfies
\[
       \dot R\le C e(1+R)+C w^{2/3}(e+R)^2(1+R)^2 .             \tag{12}
\]
For example the only unsuppressed terms from \(A-Bp\) use horizontal derivatives alone or one \(p\) derivative, costing \(Ce(1+R)\). Every \(\psi\) derivative of these coefficients has (10). The terms from the quadratic expression contain \(w\), with at least two small or \(p,Q\) factors after the displayed contractions. These checks require no smallness of \(D\) itself.

Bootstrap \(R\le M e e^{s/32}\) and \(w\le 2c_1 e^{-s/2}\) in the available range. The first characteristic identity then gives \(\mathcal D_s\log w=-1+O_M(e)\), improving the second bound. The last term of (12) is at most \(C_M e^2 e^{-s/3+4s/32}\), integrable on the entire half-line. Thus
\[
 R(s)\le e^{Ce s}(C_0e+Ce\,s+C_Me^2).
\]
Choose \(M\) large and then \(e\) small to improve the first bound, since \((1+s)e^{-s/64}\) is bounded. The constants in (11) follow. The graph stays on its chosen side at finite time, and \(w\) strictly decreases along each characteristic. At each finite time all characteristics have stayed a positive distance from the front. The angular velocity derivative in the solution, \(\mathscr H_{p\omega}+\mathscr H_{p\psi}p+\mathscr H_{pp}Q\), is bounded on each such finite interval by (11). Therefore the angular characteristic projection has a nonsingular differential, with its inverse bounded by the corresponding ordinary variational estimate on each finite interval. Compactness of the sphere and degree one give a global diffeomorphism. Equivalently the local graph may be continued by the characteristic system on the cotangent bundle. Its higher derivatives stay finite on compact regular intervals by differentiating that ordinary system with the classical coefficients. This excludes a finite graph caustic. At a physical outer boundary one uses the barrier or order argument below rather than extending the background through any singular end.

The same statement holds across the finite compactified slab of MS-5, in the following sense. At the join \(v=V_0\) change to the fixed scaled units, write \(x=1-1/v\) and write \(u\) for the shifted affine depth in these units. The actual angular relabeling at the join is a diffeomorphism depending only on \(x,\omega\), uniformly close to the identity in \(C^3\). The shifted depth is unchanged except for the fixed scale. Use the unphysical metric and the parallel frame of MS-5. With \(w=|u|,\ \psi=\log |F|\), equation (9) holds with \(x\) replacing \(s\), \(w=e^\psi\), \(A=a/u,\ B=b,\ C=c/u,\ D=E\). There is no \(-1\) in the equation for \(\mathcal D_x\log w\). Estimate (10) still holds. In fact (G2)–(G3) use the full unphysical curvature \(\bar R=\Omega d+\bar g\owedge S\); the \(LNNL\) component of the Schouten term vanishes since \(S_{aN}=0\), and in \(Nh_i\) the same components are absent. The low conormal estimates of MS-5b–c, especially (S1) and step 7, give the required bounds. The regular \(C\)-collar has \(w\) bounded away from zero. These coefficient statements use the *front-parallel* frame in the main region; in its overlap with the regular collar this frame differs by the prescribed small rotation.

Let \(s_1=\log(V_0/v_i)\) for a central launch reaching the join. After scaling, \(w(0)\) is bounded above by \(C e^{-s_1/2}\) by (11), and \(R(0)\le C e e^{s_1/32}\). On \(0\le x<1\), bootstrap twice these upper bounds with a sufficiently large common constant. The analogue of (12) now has last term at most \(C_M e^2 e^{-s_1/3+4s_1/32}\). The logarithmic velocity is \(O_M(e)\), because \(w(e+R)^2\lesssim_M e^2e^{-s_1/2+2s_1/32}\). Gronwall on the interval of length at most one gives the improved bounds, in particular
\[
              e^{-Ce x} w(0)\le w(x)\le e^{Ce x} w(0)
\]
along characteristics, and \(R(x)\le C e e^{s_1/32}\). Thus for every fixed launch the graph extends to every \(x<1\), and the smallness of \(w\) for earlier launches is preserved uniformly on the slab. No \(C^1\) convergence of the angular maps as \(v_i\to0\) is needed.

Finally, for any smooth parameter \(\rho\) labeling the graphs, differentiation at **fixed** \(v,\omega\) of (8) shows that \(\partial_\rho F\) solves a scalar homogeneous linear transport. Its value stays strictly of one sign if so initially. If the launch is at \(v_i=v_i(\rho)\), the initial value in this transport is the total derivative of the launch graph minus \(F_v v_i'(\rho)\). The same argument works in \(x\) on the outer slab. For continuation up to a graph boundary which is itself a solution, one may extend the regular coefficients locally through that boundary on compact pieces. The sign then orders neighboring members. Alternatively the difference from the boundary graph solves a linear transport with scalar potential by the integral mean value formula in \(F,dF\), so no interior graph reaches it at a finite time. The coefficients there are locally Lipschitz in angle; if needed one first restricts to a compact time interval before the first contact and uses the uniform bounds of (11) and its slab analogue to pass to the contact time. These arguments preserve strict full-rank labeling without uniform determinant bounds as the labels tend to the puncture.

