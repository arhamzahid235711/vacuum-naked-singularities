# GC-017. Explicit compatible twisted cones from the SR interior theorem

**Scope and status.** This is a construction of a nonempty family of *geometric* twisted self-similar reference interiors, their matched bounded-ratio vacuum exteriors and their regular outgoing extensions as characteristic data. It proves the background input for local comparison and the transverse front regularity directly. It includes a finite-order frozen shear argument for this family, independent of both the RSR frozen transport theorem and the SR §18 matching argument. The seed is prescribed in the original SR axis marking. The optional issue of satisfying literally the auxiliary definition of an RSR regular four-tuple after conformal normalization is distinguished at the end. A statement about the maximal development of the complete cone, its far exterior, or its future null infinity needs further arguments.

Sources here are the checked arXiv files for Shlapentokh-Rothman, arXiv:2204.09891 (SR) and Rodnianski–Shlapentokh-Rothman, arXiv:1912.08478v2 (RSR). Line numbers refer to sr/sr.tex and rsr/rsr.tex in this directory. Conventions and prior estimates refer to GC-010, GC-011, GC-015 and GC-016. All statements are at any preassigned sufficiently large **finite** order, after increasing the seed order and decreasing the smallness threshold. The coefficient observations concern only the arXiv texts.

## GC-017a. External input and raw seeds

Use SR Theorem 9.1 and its construction, Lemma 16.1, Theorem 16.1 and Proposition 17.1. These give the self-similar vacuum interior in its original double-null chart for admissible seeds, its weighted conormal estimates, and the improved regular-axis estimates used in GC-015. In particular:

* In \(u=-1,\ -1<v<0\), use \(g=\gamma\) for the cut metric, \(b\) for the shift, \(P=\Omega\underline\omega\), \(C=\Omega^{-1}\operatorname{tr}\chi\) and \(H=\Omega^{-1}\widehat\chi\) in **coordinate angular indices**. The normalization below uses \(u=-1\) unless specified. A subscript \(0\) denotes \(v=0\) from the interior. The initial controls on \(g,b,P,C,\eta\) and their increments are those of GC-011b from SR Lemma 16.1, without using SR §18. Only the rough negative powers with arbitrarily small fixed loss are used there. The constancy of \(P_0\) is part of the SR *construction*, not a formal consequence of self-similarity. In fact SR Proposition 15.1 uses Proposition 13.2, hence item 7 of Proposition 13.1 and the lapse equation of Proposition 10.1. In the defining system, lines 3344–55, the nonspherical part is \((1+v)^{-2}\mathfrak X_{\ge1}/2\) with zero boundary value. The rest is spherically symmetric. See also lines 3025, 4414, 4670, 5109 and 6264.
* The boundary data needed for the curl of \(b_0\) are exactly those of SR Theorem 9.1(3), lines 3308–10, in the modes \(2\le\ell\le\ell_0\) and \(\ell>\ell_0\). We will not need a prescription for \(\ell=1\). This avoids the discrepancy between that display and lines 2972–80, 4412. The estimate \(C_0-2=O(\epsilon_{\rm SR}^2\|T\|^2)\) is in Theorem 9.1(1), lines 3250–52. It will be used only for an optional conformal normalization. The small \(O(\epsilon_{\rm SR}\|T\|)\) bound suffices for the shear argument and nonflatness.
* The symmetry assertion used below is precisely SR Theorem 9.1(4), lines 3312–18. If \(X\) is round Killing and annihilates both seeds, the left side of its hypothesis is zero. The conclusion holds for each positive \(\hat\epsilon<\epsilon_{\rm SR}\) with the stated uniform constants. Letting \(\hat\epsilon\downarrow0\) gives invariance of the produced fields, including \(g,b\), under \(X\). This also follows by retaining the symmetry in the rotation-equivariant iteration. The quantitative argument below uses only the resulting axisymmetry of \(g_0,b_0\).
* For this raw family use GC-018 in place of the rough characteristic theorem in GC-016. The only characteristic existence input needed is the smooth theorem of Luk checked there. No results about the characteristic problem through the central vertex are needed to make this near-region vacuum solution.

Fix the needed derivative hierarchy first. Choose a sufficiently small fixed \(\gamma>0\). Choose a smooth axisymmetric \(a(\theta)\) in \([0,1]\), symmetric across \(\pi/2\), nondecreasing on the northern hemisphere, zero on \([0,\gamma]\), and one on \([2\gamma,\pi/2]\), with derivatives \(O_j(\gamma^{-j})\). One can take the integral of a fixed nonnegative smooth unit-integral bump on \((1,2)\) evaluated at \(\theta/\gamma\), and reflect. In the round polar chart let
\[
 q=d\theta^2+\sin^2\theta\,d\phi^2,\quad
 \beta(\theta)=\int_{\pi/2}^{\theta}\frac{a(x)}{\sin x}\,dx,\qquad
 B_*=\beta(\theta)\partial_\phi,\qquad
 S_g B=\mathcal L_B g-(\operatorname{div}_g B)g.
\]
The fields are smooth, including the poles, because \(\beta\) is constant near either pole. The field \(B_*\) is divergence free. Its projection onto the rotations is zero by axisymmetry and oddness of \(\beta\) across the equator. In particular \(\operatorname{curl}_q B_*\) has zero \(\ell=1\) component. By direct differentiation
\[
                  |S_qB_*|_q^2=2a^2 .
\]
Use the following two **fixed** SR seeds:
\[
 T_{\rm low}=d_\gamma\Pi_{2\le\ell\le\ell_0}\operatorname{curl}_q B_*,
 \qquad
 T_{\rm high}=d_\gamma\Pi_{\ell>\ell_0}\operatorname{curl}_q
                         \operatorname{div}_q S_q B_* .              \tag{1}
\]
The curl of a vector uses its metric dual. Choose \(0<d_\gamma\le1\) small enough that their joint \(H^{N_1-3}(q)\) norm is at most one. These are admissible in SR (264), lines 2972–74. Use the amplitude
\(\epsilon=d_\gamma\epsilon_{\rm SR}\). Constants may now depend on \(\gamma\), the fixed seeds and all the chosen derivative orders. In particular the smallness thresholds can be met by decreasing \(\epsilon_{\rm SR}\) after the other choices.

The field \(X=\partial_\phi\) satisfies the symmetry assertion. We keep the original directions, in particular the round sphere at the regular vertex. Write \(B=b_0\), \(\kappa=2P_0\) with the sign and coefficient verified below, and \(D=\operatorname{div}_{g_0}B\) in this section only. The smallness and regularity asserted for \(g_0-q,B,\eta_0,C_0-2,P_0\) follow from the external bounds and the integrable \(v\)-derivative estimates of GC-011b. That argument up to (4) on the **interior side only** needs no exterior and no profile limit theorem. In particular the derivative bounds used in the next sections apply up to a sufficiently large preassigned finite order.

## GC-017b. Boundary geometry, the twist and a nonflat regular cell

At \(u=-1\), self-similarity gives
\[
 Y=\Omega\underline\chi=-g+\tfrac12\mathcal L_b g +v\Omega\chi,\qquad
 \mu=\operatorname{tr}Y=-2+\operatorname{div}_g b+v\Omega\operatorname{tr}\chi .
                                                               \tag{2}
\]
The last terms vanish at the boundary, with conormal derivatives, by the weak power bounds. Thus \(\widehat Y_0=S_{g_0}B/2,\ \mu_0=-2+D\). Taking the trace of incoming Raychaudhuri at \(v=0\), or using GC-010 (5) with homogeneity, gives
\[
 D-BD=D^2/2+|S_{g_0}B|^2/4-8P_0+4P_0D .                       \tag{3}
\]
The angular volume here is \(dA_0\) of \(g_0\). Since \(\int D=0\), integration by parts yields
\[
 8P_0\,{\rm Area}_0=\int\left(|S_{g_0}B|^2/4-D^2/2\right)\,dA_0.
\]
It follows first that \(P_0=O(\epsilon^2)\), then from (3) that \(D=O(\epsilon^2)\), with angular derivatives by starting one order higher. Consequently \(\operatorname{div}_q B=O(\epsilon^2)\).

Project the SR curl prescriptions onto round modes. Replacing the metric by \(q\) incurs \(O(\epsilon^2)\) errors with a fixed angular derivative loss, since these differential operators are linear in \(B\) for fixed metric and \(g_0-q,B=O(\epsilon)\). On the round sphere
\[
 \operatorname{div}_q S_q B=(\Delta_q+1)B^\flat,\qquad
 \operatorname{curl}_q\operatorname{div}_q S_q B
                           =(\Delta_q+2)\operatorname{curl}_q B .
\]
The first Laplacian is rough, with nonpositive spectrum. The second formula follows by commuting a curl, or by testing exact and coexact vector harmonics. Since \(\Delta_q+2\) is invertible on \(\ell\ge2\), the two curl prescriptions and the divergence estimate give by the round Hodge inverse
\[
 B=\epsilon\big(B_*+c_\epsilon\partial_\phi\big)+O_\gamma(\epsilon^2),
 \qquad |c_\epsilon|\le C_\gamma.                              \tag{4}
\]
The undetermined rotational direction is axial by invariance. Its coefficient is zero to leading order if the \(\ell=1\) condition of the iteration is used. It plays no role below. All such estimates hold, for example, in \(C^k(q)\) for any prescribed \(k\) by choosing sufficiently many angular orders initially.

Write \(A=\int_0^\pi a^2\sin\theta\,d\theta=2-O(\gamma^2)\). The preceding integral identity and (3) now give
\[
 \kappa=2P_0=\epsilon^2 A/16+O_\gamma(\epsilon^3)>0,\qquad
 D=\tfrac12\epsilon^2(a^2-A/2)+O_\gamma(\epsilon^3).              \tag{5}
\]
Indeed \(BD=O_\gamma(\epsilon^3)\). In the angular gauge with \(W_0=1\) equation (3) is exactly the RSR \(\kappa\)-constraint. The normalization \(\kappa=2P_0\) also follows from
\( (v\partial_v+b)\log\Omega=-2P\), since the constant forcing is solved by \(-2P_0\log|v|\). In particular the isolated prescription \(\kappa=P_0/2\) in SR line 6276 cannot be used.

By angular invariance write \(B=f(\theta)\partial_\theta+h(\theta)\partial_\phi\). The two scalar functions are regular up to the endpoints, \(f\) vanishes there and \(h\) is an even radial function at either pole in regular polar distance. For finitely differentiable fields these statements are used only with a derivative reserve. To check them, use polar Cartesian coordinates \((x,y)=\theta(\cos\phi,\sin\phi)\) near the north pole. On the \(x\) axis the two components are odd in \(x\) by rotation by \(\pi\). Their restrictions give \(f(\theta)\) and \(\theta h(\theta)\), so division costs at most one derivative by integration. The south pole is identical up to orientation. Since \(f=O(\epsilon^2)\) by (4) and \(dA_0/dA_q\) is axisymmetric and \(1+O(\epsilon)\), \(\operatorname{div}_q B=D+O_\gamma(\epsilon^3)\). Hence
\[
 \begin{split}
 f(\theta)&=\epsilon^2 H_a(\theta)+O_\gamma(\epsilon^3),\\
 H_a(\theta)&=\frac{1}{2\sin\theta}\left[
     \int_0^\theta a(t)^2\sin t\,dt-\frac A2(1-\cos\theta)\right].
 \end{split}                                                     \tag{6}
\]
Integrate \((\sin\theta f)'=\sin\theta\,\operatorname{div}_q B\) from the nearer pole, so the error estimate holds uniformly with derivatives. The weighted average of \(a^2\) on \([0,\theta]\) is strictly less than its average on \([0,\pi/2]\) for \(0<\theta<\pi/2\), by the specified monotonicity. Thus \(H_a<0\) there and by reflection it is positive in the southern half. At both poles \(H_a'=-A/8\). On a fixed neighborhood of the equator \(H_a=-(1-A/2)\cot\theta/2\), with derivative \(O(\gamma^2)\) and a simple zero. All three facts persist for \(f/\epsilon^2\), allowing the middle zero to move slightly. These properties, not the exact angular gauge, will give all the damping needed below.

The two other regular corner equations are
\[
 (2-D)\eta_0-\mathcal L_B\eta_0
    =\operatorname{div}_{g_0}\widehat Y_0-\tfrac12\,d_\theta D,\qquad
 B C_0+(-1+D-4P_0)C_0=-2K_0+2\operatorname{div}_{g_0}\eta_0+2|\eta_0|^2.
                                                                  \tag{7}
\]
For the first use the incoming coordinate torsion equation with \(\bar\eta=2d_\theta\log\Omega-\eta\) and the lapse relation, or SR lines 2721–26. The term involving \(d_\theta P_0\) vanishes since \(P_0\) is constant. For the second use incoming expansion transport with Gauss as in GC-010, or SR lines 2924–31. The integrable increment bounds for \(C,\eta\) remove the \(v\partial_v\) terms, and \(v\Omega^2|H|^2\to0\). This proves (7) independently of the eventual matching.

In the normalized physical screen write \(Y_0=-{\rm Id}+Z\), where \(Z=\tfrac12 S_q B+O_\gamma(\epsilon^2)\) after the fixed \(q\) identification. The incoming derivative \(\mathcal D Y\) of GC-010 at \(v=0\) is \(O_\gamma(\epsilon^2)\). Indeed it annihilates the identity, the \(v\partial_v\) derivative of the increment tends to zero, and both the drift and the incoming spin are \(O(\epsilon)\). Thus incoming Sachs gives
\[
 F_0=r^2\Omega^2\underline\alpha\big|_0
   =-\mathcal D Y|_0-Y_0-Y_0^2-4P_0Y_0
   =\tfrac12 S_qB+O_\gamma(\epsilon^2).                        \tag{8}
\]
In particular \( |F_0|=\epsilon/\sqrt{2}+O_\gamma(\epsilon^2)\) on the bulk angular band \(a=1\). By GC-011b (4), \(F-F_0=O_\gamma(\epsilon |v|^{.90})\) at \(r=1\). Fix one sufficiently small negative \(v_c\) in the ordinary interior and then decrease \(\epsilon\). A compact subcell about \(u=-1,v=v_c\) in an open angular band with \(a=1\) thus has nonzero curvature. Its homothetic copies consist of regular points at every smaller scale. This is a tensor statement independent of any possible cancellation in scalar curvature invariants.

Finally the Hawking mass ratio is strictly positive of order \(\epsilon^2\). To see it without an asymptotic expansion of \(H_0\), integrate the second equation of (7) and use Gauss–Bonnet to get
\((1+4P_0)\int C_0\,dA_0=8\pi-2\int|\eta_0|^2\,dA_0\).
The negative of the renormalized curvature is \(-\check\rho=K_0+C_0\mu_0/4\) in the unit normalization. Thus
\[
 \int(-\check\rho)\,dA_0
  =\frac{16\pi P_0+\int|\eta_0|^2\,dA_0}{1+4P_0}
       +\tfrac14\int(C_0-2)D\,dA_0
  \asymp_\gamma\epsilon^2 .                                     \tag{9}
\]
The last term is \(O_\gamma(\epsilon^3)\). The ratio of Hawking mass to area radius is this integral divided by \(8\pi\). Homogeneity makes the ratio independent of scale.


## GC-017c. The shear sign and a direct high-order transport argument

Here is a verification of the coefficient in the singular shear equation. Use \(\mathsf D=\partial_u+b\) for the physical incoming vector and let \(\nabla_{\mathsf D}\) denote its projected derivative. The incoming shear structure equation implies
\[
 \nabla_{\mathsf D}H+(\mu/2-4P)H
     ={\cal E}-\tfrac12 C\widehat Y,\qquad
 {\cal E}=\nabla\widehat\otimes\eta+\eta\widehat\otimes\eta .      \tag{10}
\]
Indeed the unrescaled incoming shear equation has \(+2\underline\omega\widehat\chi\) on the right. Differentiating \(\Omega^{-1}\) contributes another \(+2P H\) on the right because \(\mathsf D\log\Omega=-2P\). In coordinate indices
\[
 \nabla_{\mathsf D}H=(\partial_u+\mathcal L_b)H-2Y^C{}_{(A}H_{B)C},
 \qquad \partial_uH=v\partial_v H-H\quad(u=-1)
\]
where the latter is degree-one homogeneity. Substitute (2), and set
\[
 {\mathscr L}_{g,b}M=\mathcal L_b M-(S_g b)^C{}_{(A}M_{B)C}
                         -\tfrac12(\operatorname{div}_g b)M .
\]
The result, first in projected and then in coordinate form, is
\[
\begin{split}
 v\Omega\nabla_4H+\mathscr L_{g,b}H-4PH+v\Omega\operatorname{tr}\chi\,H
     &={\cal E}-\tfrac14 C S_g b,\\
 v\partial_v H+\mathscr L_{g,b}H-4PH
     &={\cal E}-\tfrac14 C S_g b+v\Omega^2|H|^2g .                \tag{11}
\end{split}
\]
For the second line \(2(\Omega\chi)^C{}_{(A}H_{B)C}
=\Omega\operatorname{tr}\chi\,H+\Omega^2|H|^2g\), by the trace-free two-dimensional square identity. Alternatively in SR lines 2577–82 apply the product rule to \(\Omega\widehat\chi=\Omega^2 H\). Its scalar multiplier contributes \(2(v\partial_v+b)\log\Omega=-4P\). Thus the plus sign on the left of both displays at SR lines 6409 and 6414 is erroneous. With the minus sign one obtains \(-4P_0=-2\kappa\) as required for damping. The forcing coefficient in (11) is \(-1/4\) on \(CS_gb\), in agreement with SR's geometric identity.

We give a direct proof of the needed frozen transport theorem for the family (1). Fix a finite integer \(J\), large enough for all needed original angular, conormal, affine-gauge and rough characteristic estimates with reserve. Let
\[
 {\cal A}=\mathscr L_{g_0,B}-2\kappa,\qquad
 F_*=\nabla_0\widehat\otimes\eta_0+\eta_0\widehat\otimes\eta_0
                                -\tfrac14 C_0 S_{g_0}B .
\]
In what follows \(F_*\) denotes a shear forcing, distinct from the incoming extreme \(F\) in GC-010. Let \(\Phi_s\) be the flow of \(B\) for \(s\ge0\).

**Growth of the angular flow.** Given any sufficiently small number \(\beta_*>0\), one may take \(\gamma\) sufficiently small and then \(\epsilon\) sufficiently small so that
\[
                   \|d\Phi_s\|_\infty\le C_{\epsilon,\gamma}
                                       e^{\beta_*\epsilon^2 s}.   \tag{12}
\]
The prefactor need not be uniform. Indeed let \(\theta_s\) solve \(\dot\theta_s=f(\theta_s)\). Then
\(\partial_\theta\theta_s=\exp(\int_0^s f'(\theta_t)\,dt)\). By (6), \(f'\) is negative on sufficiently small fixed polar caps and at most \(\beta_*\epsilon^2/2\) on a fixed equatorial neighborhood. On the compact regions between these neighborhoods \(|f|\ge c_\gamma\epsilon^2\) and \(|f'|\le C_\gamma\epsilon^2\). Every trajectory traverses each such interval at most once because of one-dimensional autonomous flow. Thus the time spent there is at most \(C_\gamma\epsilon^{-2}\), and \(\partial_\theta\theta_s\le C_\gamma e^{\beta_*\epsilon^2s/2}\). Also \(\phi_s=\phi+\int_0^s h(\theta_t)\,dt\), so \(|\partial_\theta\phi_s|\le C_{\epsilon,\gamma} e^{\beta_*\epsilon^2 s}\). The third coefficient of the differential in a round orthonormal frame is \(\sin\theta_s/\sin\theta\). It is bounded since trajectories beginning near the poles stay in the respective cap moving towards that pole, and all other initial sines are bounded below by a fixed number. This proves (12) including the poles by continuity. The proof only uses a finite reserve in (6), and does not estimate the differential of the inverse flow by that of the forward flow.

**Tensor transport.** For a symmetric covariant angular two-tensor the operator \({\cal A}\) can be written
\[
             {\cal A}=\nabla^0_B+{\cal R}+(D/2-2\kappa){\rm Id},   \tag{13}
\]
where \({\cal R}\) is the skew action of \(\operatorname{Alt}\nabla^0 B\) on the two tensor slots and \(\nabla^0\) is for \(g_0\). This follows by splitting \(\nabla^0 B\) into symmetric and skew parts in the coordinate Lie derivative. The trace-free and pure trace bundles are invariant. By (5) and \(a^2\le1\),
\[
 D/2-2\kappa=\tfrac14\epsilon^2(a^2-A)+O_\gamma(\epsilon^3)
                      \le -\epsilon^2/5
\]
for sufficiently small \(\gamma,\epsilon\). The homogeneous solution operator \(S_s\) of \(\partial_s M={\cal A}M\) therefore has \(C^0\) norm at most \(e^{-\epsilon^2s/5}\). Its value at \(x\) uses the initial tensor at \(\Phi_s(x)\), transported by an isometry times the scalar decay. For \((\nabla^0)^jM\), \(j\le J\), the principal transport is (13) on the original two slots plus \(\nabla_i B^k\) acting on each of the \(j\) derivative slots. The remaining terms are smooth coefficients times \((\nabla^0)^iM,\ i<j\). This follows by the product rule and the Ricci commutator, which on commuting two angular derivatives inserts a curvature coefficient and loses two derivatives of the transported field. On the derivative slots the integrating operator is precisely the pullback by \(d\Phi_s\). For example this is the equation obtained by differentiating scalar pullback once on a covector. The other slots undergo the pointwise isometric transport and scalar decay above. Consequently the top homogeneous solution operator for order \(j\) has norm at most
\(C_{\epsilon,\gamma,J}e^{-(1/5-j\beta_*)\epsilon^2s}\).
Choosing \(J\beta_*<1/100\), applying variation of constants and induction on \(j\) yields
\[
              \|S_s M\|_{C^J}\le C_{\epsilon,\gamma,J}
                         e^{-\epsilon^2 s/8}\|M\|_{C^J}.           \tag{14}
\]
Indeed the polynomial losses from the finite triangular induction are absorbed by the difference of these two exponents. Norms for \(q\) and \(g_0\) are equivalent at the available orders. The argument is valid for all angular tensors of this type, including ones without axisymmetry.

Define
\[
 H_0=-\int_0^\infty S_s F_*\,ds .
\]
This converges in \(C^J\). Differentiating in \(s\) proves \({\cal A}H_0=F_*\) in one lower angular order. It is the unique stationary solution there by (14). Solve the outgoing frozen problem
\[
        \lambda\partial_\lambda H_*+{\cal A}H_*=F_*,
                       \qquad H_*(a_0)=0,\qquad \lambda>0 .       \tag{15}
\]
With \(s=-\log(\lambda/a_0)\) its solution is \(H_0-S_s H_0\). In particular it converges in all required angular orders with positive power \(O_{\epsilon,\gamma}(\lambda^{\epsilon^2/8})\) for fixed seed. This includes its conormal increments since the equation trades each \(\lambda\partial_\lambda\) for one angular derivative. For **uniform** smallness away from the trace use the distinct upper transport estimate GC-010 (4), which uses only \(O_\gamma(\epsilon)\) coefficients and forcing and a zero terminal value. No constant from (12)–(14) or the stationary inverse enters that estimate.

**Interior limit.** Set \(x=-v\). Equations (11) and the weak power estimates GC-011b give directly
\[
 v\partial_vH+{\cal A}H=F_*+R_H,\qquad
             R_H=O_\gamma(\epsilon x^{3/4})                     \tag{16}
\]
with any required finite reserve of angular and \(v\partial_v\) derivatives. Indeed \(g-g_0=O(x^{1-})\), \(b-B,\eta-\eta_0,P-P_0=O_\gamma(\epsilon x^{1-})\), \(C-C_0=O(x^{1-})\), \(H,\partial_\theta H=O_\gamma(\epsilon x^{0-})\). The \(C-C_0\) difference multiplies a small \(S_gb\). The term with \(v\Omega^2|H|^2\) has the same margin, and \(\mathscr L_{g,b}-\mathscr L_{g_0,B}\) acting on \(H\) costs at most one angular derivative. Choose the finitely many auxiliary losses sufficiently small before fixing the data. One may apply (14) to all \(g_0\) tensor components of (16), since (13) holds also on the pure trace part. Alternatively the pure \(g_0\) trace is \(O_\gamma(\epsilon x^{1-})\) by the changing metric. Putting \(s=-\log(2x)\) and using (14) in variation of constants proves
\[
             H-H_0=O_{\epsilon,\gamma}(x^{\epsilon^2/8}).         \tag{17}
\]
Its conormal derivatives through any required lower finite order have the same bound by (16), paying an angular derivative per transverse logarithmic derivative. This proves equality of the two shear traces. It also shows directly why a lapse coefficient with the opposite sign would not give the same argument.


## GC-017d. The matched exterior and the affine junction

We use the original \(u,v\) now on both sides, with \(r=-u,\lambda=v/r\). All powers below are local on compact \(u<0\) intervals. The uniform scaled bounds separately hold by GC-010 and GC-011. Use the incoming data of GC-016c with \(W_0=1,\ g_0,B,\ \zeta=\eta_0\) at the corner, and the outgoing prescription (15) and GC-016 (2) with \(C_0\) from the interior. Equation (3) is the incoming constraint. Both remaining equations (7) are the stationary equations (2) in GC-010. At scale \(r=1\) the incoming trace of \(\widehat Y_0\) is \(S_{g_0}B/2\), so (15) is exactly (3) of GC-010. All angular data required there are small except for the stationary shear, for which only a qualitative finite value and the uniform weighted estimate (4) of GC-010 were used. Consequently GC-018, using the a priori estimates of GC-010 and GC-016 §e, gives the required vacuum exterior through any fixed ratio \(L>1\), \(v<a_0\), with the stated dyadic estimates to the chosen order. This application uses only smooth characteristic and spacelike existence. The older route through a rough local theorem and continuation criterion in GC-016 is optional. The argument makes no subsequent use of an exactly stationary exterior away from the boundary.

We check the positive Hölder margin in an actual affine coordinate, including high tangential derivatives. This matters because the smallness estimates with arbitrarily weak negative powers in GC-011 do not, by themselves, give a loss smaller than a fixed multiple of \(\epsilon^2\) after changing coordinates.

**Lapse at fixed seed.** At \(r=1\) in the interior put \(x=-v,\ s=-\log(2x)\) and \(\psi=\log\Omega+\kappa\log x\). Then
\[
 \partial_s\psi=B\psi+R_\psi,\qquad
 R_\psi=2(P-P_0)+(b-B)\log\Omega .
\]
The vector difference acts by angular differentiation. The weak power bounds give \(R_\psi=O_\gamma(\epsilon x^{3/4})\) with the needed angular and conormal orders. In particular \(\psi\) is bounded at fixed seed by the scalar characteristic formula. For every preassigned \(\alpha_*>0\), (12) and the commuted scalar version of the proof of (14) yield
\[
 |\partial_\theta^a \partial_s^j \psi|
         \le C_{\epsilon,\gamma,J} x^{-\alpha_*\epsilon^2}
                    \quad (a+j\le J).                         \tag{18}
\]
To see the order of choices, take \(\beta_*J<\alpha_*/2\) in (12). The differential on the \(a\) slots then costs at most \(C_{\epsilon,\gamma}e^{a\beta_*\epsilon^2s}\) and the lower-order commutators give only finite polynomial losses in \(s\). Absorb the latter with the remaining exponent. The same estimate for \(s\)-derivatives follows by trading them for angular derivatives. This uses a smaller choice of the fixed \(\gamma\) when required, **before** choosing \(\epsilon\). There is no inverse power of \(\epsilon\) in the exponent comparison. The qualitative prefactor in (18) may depend on \(\epsilon\).

**Coordinate change.** Write \(m=\Omega^2,\ I=\int_0^\lambda m(\tau,z,\theta)\,dz\), and
\[
                       \widehat v=r I .
\]
In the interior \(m=x^{-2\kappa}e^{2\psi}\), \(x=|\lambda|\). Thus \(|I|\asymp_\epsilon x^{1-2\kappa}\). On any required finite list of orders the dimensionless factors \(x^{2\kappa}m,\ x^{-2\kappa}m^{-1},\ x^{-1+2\kappa} I\) and their inverses where used have conormal and angular derivatives \(O_\epsilon(x^{-\alpha\epsilon^2})\) for any preassigned \(\alpha>0\), by taking \(\alpha_*\) in (18) small enough. This follows by finite product expansion using the bounded undifferentiated \(\psi\), and integrating \(x^{-2\kappa-\alpha\epsilon^2}\) from zero. Conormal differentiation of the integral can use integration on the fixed interval after putting \(z=\lambda y\). Inverses use the lower bounds above. In the exterior the same assertions hold with bounded derivatives by the corresponding \(W\) estimates and \(m=\lambda^{-2\kappa}W^2\).

On compact \(r>0\) intervals, differentiation in the new tangential variables and with \(\widehat v\partial_{\widehat v}\) is given by
\[
 \begin{split}
 \widehat v\partial_{\widehat v}&=\frac{I}{\lambda m}T,\qquad
 \partial_{\widehat\theta^A}=\partial_{\theta^A}
                   -\frac{\partial_{\theta^A}I}{\lambda m}T,\\
 r\partial_r\big|_{\widehat v}
      &=-\partial_\tau\big|_\lambda+
                    \frac{\partial_\tau I-I}{\lambda m}T ,
 \qquad T=\lambda\partial_\lambda .
 \end{split}                                                    \tag{19}
\]
These are also GC-011 (6) after undoing time reversal. At fixed seed the finite number of factors in any prescribed composition of (19) have combined loss \(<\epsilon^2/32\), by choosing the preceding \(\alpha\) sufficiently small. No such loss acts on leading functions independent of \(\lambda\), since the \(T\)-part then vanishes. The order choices are finite, so (12), (14) and (18) can be imposed together.

**Conormal traces in the original variables.** The bounds in (17) on the interior imply the needed convergence of the normalized \(X=r\Omega^{-1}\chi\) in the physical orthonormal frame and in normalized coordinate indices, since all the angular isometries have regular increments. On the exterior, (15), the initial comparison and the uniform estimates give \(X-X_0=O_\epsilon(\lambda^{\epsilon^2/8})\). Here \(X_0\) denotes its normalized boundary value in the parallel screen. For clarity, GC-010 (25) alone only asserted a weaker estimate for conormal derivatives of this particular field. To obtain the positive power for these derivatives, write \(X_*=C_0{\rm Id}/2+H_*\) in that fixed screen and use
\[
 T(X-X_*)=-\lambda m(X^2+A-A_*)-\lambda(m-m_*)A_* ,
 \qquad m_*=\lambda^{-2\kappa}W_0^2.
\]
Here \(A\) on the right is the curvature field of GC-010, not the cutoff integral in (5). By GC-010 (4), (11), (25), the right side is \(O_\epsilon(\lambda^{.40})\) including the needed lower conormal derivatives. This proves every estimate containing one \(T\), after adding back the rapidly converging \(T H_*\). For pure \(D_{\rm null}=r\partial_u|_v\) derivatives, use the incoming \(X\) equations (6) of GC-010 with Gauss substituted. After subtracting the stationary equation each difference gains the desired power by induction, using the already controlled regular increments of \(Y,P,B,\eta,\mathfrak c,U,\mathfrak a\). This procedure costs finitely many spare angular derivatives. Since \(D_{\rm null}-T=\partial_\tau|_\lambda\), it controls all tangential derivatives used in (19).

**Metric and its first transverse derivative.** The original cut metric components are denoted by \(\gamma_{AB}\). In the new coordinates the exact identities are
\[
 \begin{split}
 g_{u\widehat v}&=-2,\qquad g_{\widehat v A}=g_{\widehat v\widehat v}=0,
 \qquad g_{AB}=\gamma_{AB},\\
 g_{uA}&=2\,\partial_A^{\rm old}\widehat v-b_A,\qquad
 g_{uu}=4\,\partial_u^{\rm old}\widehat v+|b|^2_\gamma,\\[2pt]
 \partial_{\widehat v}\gamma_{AB}&=2\Omega^{-1}\chi_{AB},\\
 \partial_{\widehat v}g_{uA}&=4\eta_A-b^B\partial_{\widehat v}\gamma_{AB},\\
 \partial_{\widehat v}g_{uu}&=-16\Omega\underline\omega-8b^A\eta_A
                         +b^A b^B\partial_{\widehat v}\gamma_{AB}.
 \end{split}                                                    \tag{20}
\]
For instance \(\partial_{\widehat v}=m^{-1}\partial_v\) and \(\partial_v b^A=-4m\zeta^A\), so the old angular lapse derivative combines with \(\zeta_A\) to give \(\eta_A\). The factor on the mixed component's metric variation is \(-1\), not \(-1/4\) as on the final line of SR's computation near 6482. For the last line use \((\partial_u+b)\log\Omega=-2\Omega\underline\omega\). These formulas also show directly that the first derivatives are independent of any ambiguity in the old singular lapse.

The old derivatives of \(\widehat v\) in the second line tend to zero on each side by the integral estimates. The remaining quantities determining the metric and its transverse derivative have the same traces by (2), (7), (15)–(17) and the matched \(P_0\). Equations (18)–(19) transfer the convergence with powers, including all preassigned tangential orders and one further \(\widehat v\partial_{\widehat v}\). In particular, for \(\sigma=\epsilon^2/32\) and each such tangential word \(J'\),
\[
 \begin{split}
 \left|\partial_{\tan}^{J'}(\partial_{\widehat v}g
                       -\partial_{\widehat v}g|_0)\right|
                       &\le C_{\epsilon,J'}|\widehat v|^\sigma,\\
 \left|\partial_{\tan}^{J'}\partial_{\widehat v}^2g\right|
                       &\le C_{\epsilon,J'}|\widehat v|^{-1+\sigma}.
 \end{split}                                                    \tag{21}
\]
Indeed \(x^{\epsilon^2/8-\epsilon^2/32}=O_\epsilon(|\widehat v|^\sigma)\) for \(\kappa>0\) small. Integrating the second line between two points on one side gives \(C^{0,\sigma}\) continuity of \(\partial_{\widehat v}g\) there. Equality of traces gives the same modulus across the junction. Thus the matched metric is \(C_{\widehat v}^{1,\sigma}C^m_{u,\theta}\) to the prescribed finite tangential order.

The coordinate Christoffel symbols are continuous, with weak first derivatives locally \(L^1\), by (21). The mixed-index Riemann tensor is therefore locally \(L^1\) and is the piecewise classical tensor. Indeed integration by parts across either side has cancelling boundary terms because the traces agree. The product of Christoffel symbols is continuous. The Ricci tensor vanishes as a distribution. In particular there is no impulsive curvature sheet supported on the front. This is also an independent verification of the no-defect reference junction, avoiding products of separately singular expressions in the old frame.


## GC-017e. The marked vertex, the spatial collar and explicit tame free data

Let \(a_0>0\) be small and take the design cone \(u_{\rm old}=-a_0^2\). Dilate the old coordinates by \(a_0^{-2}\) and the metric by \(a_0^{-4}\), so the design cone is now \(U=-1\) and the other original null coordinate is \(V\). The original region has a strict margin on every fixed punctured spatial annulus \(U+V=0,\ 0<V\le R\) needed in the argument, by choosing \(R a_0^2<a_0\) with room to spare. Use \(V_b=3,\ L=24\) in UE-001. Thus the required spatial ball has radius \(4L=96\), i.e. \(V\le48\) on \(U+V=0\), and choose \(48a_0^2<a_0\) with a strict margin. The large ball, including the region \(U<-1\), is an auxiliary pre-truncation region for repair and comparison. In the physical time orientation the design cone \(U=-1\) is the **past** null boundary of the retained portion \(U\ge-1\), since \(U\) is nondecreasing on future causal curves. Before the spatial face this portion has \(-1\le U<0,\ U\le V\le -U\), with \(V=U\) the regular centre. Its spatial boundary in the punctured face has \(0<V=-U\le1\). The larger spatial ball does not become part of the marked cone's past boundary. In the reversed evolution the same cone is an upper boundary only after restricting the already constructed comparison domain. The smallness estimates of GC-010 hold at the required finite orders on a fixed relative two-sided collar of the spatial slice. For the \(C^{j,\alpha}\) norms of the data one takes an extra bounded derivative on slightly enlarged scaled annuli and applies the mean value bound. The original timelike interior extends to every positive homothetic scale. These facts provide the margins required in the comparison and the marked vertex argument.

In the original angular gauge there is no fixed relabeling of the direction sphere to account for. Use the regular Cartesian coordinate tetrad at \(p\), the point \(U=V=-1\) in the interior, as in GC-015. The metric is Minkowski at the axis in that original Cartesian marking. The transition to the regular wave chart is \(C^1\) there. The curves \(U=-1,\theta=\text{constant}\) are null geodesics with affine velocity \(\Omega^{-2}\partial_V\). Since \(\Omega\to1\) at the vertex, their marked initial velocities in the Cartesian chart are \(\partial_t+\omega^i\partial_{x^i}\) for \(\omega\in S^2\). In the regular chart the geodesic equation extends them to \(p\). The affine length variable \(\Lambda\), zero at \(p\), is
\[
                \Lambda=\int_{-1}^V\Omega^2(-1,z,\omega)\,dz.
                                                                  \tag{22}
\]
This is a normalized vertex clock, not the local affine coordinate with zero at the singular front. The front intersects the ray at \(\Lambda_H(\omega)=1+O(e)\). On every regular compact part out to any fixed \(V>1\) in the chart, \(\Lambda=V+1+O(e)\). Here \(e\) is an arbitrarily small bound on the scaled reference estimates, possibly a small power of the seed amplitude \(\epsilon\). The assertions include as many angular derivatives in the old marking as needed by the subsequent regular extension. Indeed the integrated lapse estimate on the interior follows from GC-011b on \([-1/2,0]\) and the regular axis bounds of SR Proposition 17.1 on the remaining piece. The exterior uses \(m=\lambda^{-2\kappa}W^2\) with differentiated integrable estimates. On compact positive \(V\) intervals separated from zero all ordinary derivatives of the clock at the required orders obey the corresponding smallness. For uniformity of high angular derivatives of the integral one differentiates before integration, with the preassigned small power losses. No upper bound for a derivative of the *inverse* of the old clock at the singular cut is used.

For the free data on an outgoing ray chart use
\[
  \gamma_C=\phi^2 c,\quad
  \phi=(\det\gamma_C/\det q)^{1/4},\quad \det c=\det q,\qquad
  S=\tfrac12 c^{-1}\partial_\Lambda c .
\]
The norm \(|S|^2\) is \(\operatorname{tr}(S^2)\), equivalent to any fixed round component norm when \(c\) is close to \(q\). Switching from \(V\)-cuts to \(\Lambda\)-cuts does not change the cut components at the same events because the tangent corrections are multiples of the null kernel. At the vertex \(\phi(0)=0,\ \partial_\Lambda\phi(0)=1\), \(c(0)=q\) in this marking. On the segment out to any fixed regular terminal cut,
\[
 \sup|c-q|\le Ce,\qquad
 \sup_\omega\int \Lambda |S|^2\,d\Lambda\le C e^2.             \tag{23}
\]
For a proof, on a sufficiently short vertex segment the Jacobi matrix in a parallel screen is \(J=\Lambda{\rm Id}+O(e\Lambda^3)\), \(J'={\rm Id}+O(e\Lambda^2)\), by integrating \(J''=-R_{\cdot L\cdot L}J\) with the regular curvature bound of GC-015. This proves (23) there and precludes a zero of the area. On a compact regular subannulus the same estimates follow from the original metric bounds with radius bounded below. At the front use (1)–(4) of GC-011. The physical shear in the normalized affine parameter is the trace-free part of \(X\) divided by \(r=1\), up to sign of time orientation. It is at most \(Ce\,w^{-.04}\), where on this cone \(w=|\Lambda-\Lambda_H(\omega)|\). The angular metric is uniformly close to \((V+1)^2q\). Thus the square is integrable uniformly on each ray; the shift \(\Lambda_H(\omega)\) is inside the ray integral. Positivity and embedding follow from the double-null chart and regular axis marking. Equation (21) gives a genuine continuous affine shear at fixed seed. Estimates in (23) are uniform even when that pointwise value is large.

Here is an explicit choice of the regular completion. Fix it for the reference **before** choosing any core repair or taking any repaired limit. For example take \(0<c_*<1/100\) sufficiently small for the regular overlap in UE-005–006. Choose \(V_J=V_0=1+c_*\in(1,10/9)\) and preserve the original solution on an open interval about the crossing and out through \(V=1+6c_*\). The available fixed ratio in GC-018 can be taken larger than two, so this is inside the regular cone region. After choosing the seed size \(e\ll c_*\), the retained interval contains the marked affine interval \([2-4c_*,2+5c_*]\), by (22). Put \(v=V/V_J\) and rescale the metric by \(V_J^{-2}\) for this paragraph, so that \(v=1\) at the join and \(b_0=1/V_J\in(.9,1)\). In particular \(v\) on the regular part is the old incoming optical clock from the spatial face, with the corresponding constant rescaling. The normalized affine clock is \(\ell=\Lambda/V_J\). Take for example \(v_A=(1+6c_*)/V_J,\ v_B=(1+10c_*)/V_J\). On the retained part one has
\[
  l=d\ell/dv=\Omega^2,\quad
  c-q=O(e),\quad \phi-(v+b_0)=O(e),\quad l-1=O(e)
\]
on the regular compact collar, with enough ordinary derivatives. The nonaffinity of physical \(\partial_v\) is \(k=(\log l)'\). Choose a cutoff equal to one on a neighborhood of \(v\le v_A\) and zero slightly before the end of the available regular segment and before \(v_B\). Extend the logarithms \(\log(q^{-1}c)\) and \(\log l\) by multiplying by this cutoff and setting zero beyond its support. Exponentiating gives a positive definite determinant-normalized \(c\) and \(l>0\), with \(c=q,\ l=1\) for \(v\ge v_B\). The matrix logarithm is symmetric relative to \(q\) and trace free. All bounds at the retained join persist, and \(\partial_v\log l=O(e)\) on the regular interval. If desired make the tail clock translation constant by adding to \(l\), in the open gap between the cutoff and \(v_B\), a fixed smooth unit-integral bump times \(b_0+v_B-\ell(v_B,\omega)\). This is \(O(e)\) through the same angular orders and preserves positivity. Thus one can impose exactly \(\ell=v+b_0\) in the tail, so the physical affine cuts there are the old large \(v\)-cuts up to a common additive constant.

Determine \(\phi\) by the actual outgoing Raychaudhuri equation with the original value and first derivative at \(v_A\):
\[
 \phi''-k\phi'=-\tfrac12\operatorname{tr}
             \left((\tfrac12 c^{-1}\partial_v c)^2\right)\phi .
                                                                  \tag{24}
\]
All primes in (24) are \(v\) derivatives. By uniqueness this agrees on an open overlap with the old solution, including all available tangential jets. On the compact transition the coefficients are \(O(e)\), and the squared-shear coefficient is \(O(e^2)\). Integration and commutation in the angular variables give \(\phi-(v+b_0)=O(e)\) in the prescribed regular orders. On the tail it is exactly \(A_1(\omega)v+B_1(\omega)\), with \(A_1-1,B_1-b_0=O(e)\), and \(A_1>0\). This is an everywhere positive solution after the vertex. The metric is asymptotically flat in the characteristic sense of RSR Lemma 10.1 by the cut clock \(A_1 v+B_1\), and the generator velocity is physically affine there. The original normalized \(\Lambda\)-clock remains the marking. In that clock the intrinsic equation gives
\[
   \partial_\Lambda\phi(\infty)
       =1-\frac12\int_0^\infty |S|^2\phi\,d\Lambda,\qquad
            1-Ce^2\le\partial_\Lambda\phi(\infty)\le1 ,
\]
where \(\phi\) is returned to the same units as \(\Lambda\). Use (23), the transition bounds, vanishing tail shear, and \(0<\phi\le\Lambda\). Thus (23) holds for the entire cone. No angular regularity of the optical change at the rough cut is implicitly needed for the compact transition.

Finally with \(x=1-1/v\) the function
\((1-x)^2\gamma_C\) is \(C^{80}\) close to \((1+b_0(1-x))^2q\) through \(x=1\) by taking enough spare orders. On the far portion this follows directly from \((A_1+B_1(1-x))^2q\) and on the compact portion from the regular estimates. The physical nonaffinity is \(C^{78}\) small and supported in a fixed compact portion. The unrestricted spatial and cone collars meet along an *actual* vacuum overlap, so the transverse jets at the join are supplied by the old solution. These are the free and corner data assumptions of MS-5a for the reference at finite order. In the true marked units one can take \(L_b=4\). Indeed \(\Lambda=V_J(v+b_0)\) on the terminal portion if the bump is used, and throughout the compact transition the clock has a positive lower derivative bound and \(O(e)\) deviation from \(V+1\) with as many preassigned ordinary derivatives as needed. Thus on the regular segment from a neighborhood of the crossing through \(\Lambda=L_b+2\), \(c-q=O(e)\) in \(C^{87}\), \(\phi-\Lambda=O(e)\) in \(C^{86}\) in the same units, \(c=q\) for \(\Lambda\ge L_b\), and the slope is strictly positive. These give the controlled continuation in UE-006 independently of the repaired metrics. The later auxiliary normalization of the future clock may be chosen exactly as in UE-006. It agrees with \(V\) near the join and need not coincide throughout the transition with the clock used to describe these **marked** data. Smoothness at every order there is an assumption on the independent smooth repairs, not an inference about a finite-order SR seed.


## GC-017f. Optional choice satisfying the literal regular-tuple hypothesis

For the raw family (1) we deliberately used its actual sphere \(g_0\). That proof obtained the geometric equations and all the estimates directly. The final auxiliary definition of a regular tuple in RSR Definition 4.5 additionally fixes an exact coexact part of \(B\) in uniformized angular coordinates. It does not follow just from the expansion (4). Here is a separate route to that auxiliary condition if one takes **also** SR Propositions 18.1 and 18.2, lines 6101–05 and 6178–84, as external theorems in their stated form. This route avoids assuming extra normalization in their output. It is not needed for §§a–e.

Use as divergence-free prescribed field \(z=\epsilon B_*\) in SR Proposition 18.1, choosing \(a\) in §a with transition supported in \([5\gamma/4,7\gamma/4]\) and its reflection. Keep \(\gamma\) fixed and choose the amplitude as before, so that the hypothesis at SR line 5990 holds. This invokes the proposition for a specified divergence-free field. The upper integration limit in SR's subsequent displayed definition of “fine-tuned” at line 6188 is printed as \(0\), which would give only a rigid rotation. Here the upper limit is \(\theta\), exactly the seed in RSR Definition 4.4 and the later display in SR Lemma 18.3. A rigid rotation alone gives no first-order twist.

By SR Proposition 18.2, taking arbitrarily small \(\hat\epsilon\) for this exactly invariant input, the resulting seeds are axisymmetric. SR Theorem 9.1(4) then gives a rotational isometry in the original marking. The conformal compatibility assertion gives, after a small angle-only diffeomorphism,
\[
        g_0=e^{2\varphi}q,\qquad
        B=\epsilon B_*+\nabla_q F,\quad \int F\,dA_q=0 .            \tag{25}
\]
The second follows from equality of round curls by Hodge on the sphere. The smallness of the diffeomorphism and the raw estimates give \(\varphi,B=O_\gamma(\epsilon)\) at high finite order. Equations (3) and (7) are geometric. As in §b they imply \(P_0,D,\operatorname{div}_q B=O_\gamma(\epsilon^2)\) and hence \(F=O_\gamma(\epsilon^2)\). Also \(K_0-1=O_\gamma(\epsilon^2)\). For the last assertion, (7) gives
\[
 \eta_0=\tfrac14\operatorname{div}_q S_q B+O_\gamma(\epsilon^2),
 \qquad
 \operatorname{div}_{g_0}\eta_0
      =\tfrac14(\Delta_q+2)\operatorname{div}_q B+O_\gamma(\epsilon^2)
      =O_\gamma(\epsilon^2).
\]
Use \(C_0-2=O_\gamma(\epsilon^2)\) from SR Theorem 9.1(1) in the second equation of (7). Each step costs only finitely many angular orders. In particular \((\Delta_q+2)\varphi=O_\gamma(\epsilon^2)\) by the formula for conformal Gauss curvature. Only its \(\ell=1\) part may still be of order \(\epsilon\).

We check that the raw rotational symmetry is still axial in the chart (25). Let \(X\) denote its transferred infinitesimal generator. It is Killing for \(g_0\), so is round conformal Killing and can be written \(X=J_c+\nabla_q\ell_d\), where \(J_c=c\times n,\ \ell_d=d\cdot n\) on the round unit sphere with position vector \(n\). Let \(e\) be the axial unit vector, \(J_e=\partial_\phi\), and \(c=c_\parallel e+c_\perp\) with \(c_\perp\perp e\). Since the original symmetry preserved the full data, \([X,B]=0\). Taking the round curl and using that a round Killing field commuted with a gradient gives a gradient shows
\[
 \left\|\operatorname{curl}_q[J_{c_\perp}+\nabla_q\ell_d,\,
                         \beta J_e]\right\|_\infty
                  \le C_\gamma\epsilon |d|.                      \tag{26}
\]
The linear map on the left is injective in \((c_\perp,d)\). In a polar cap \(\beta\) is a nonzero constant, and \([\nabla_q\ell_d,J_e]\) is a gradient, so the vanishing of the curl there forces \(c_\perp=0\) by the curl formula for a rotation. On the band \(a=1\), the axial component satisfies \([\nabla_q\cos\theta,\beta J_e]=-J_e\), with nonzero axisymmetric curl away from the equator. For \(d\perp e\) put \(\ell_d=\sin\theta\,m(\phi)\), where \(m''=-m\). A direct calculation gives
\[
 \operatorname{curl}_q[\nabla_q\ell_d,\beta J_e]
  =\frac{(\sin^2\theta\cos\theta\,\beta')'+\sin\theta\,\beta'}
          {\sin\theta}\,m(\phi)
  =\frac{2\cos^2\theta}{\sin\theta}\,m(\phi)
\]
on that band, up to the overall orientation of curl. Distinct azimuthal modes separate these two tests. This proves injectivity, hence the left side of (26) bounds \(c_\gamma(|c_\perp|+|d|)\) for a positive fixed \(c_\gamma\) by finite-dimensional compactness. For small \(\epsilon\), \(X=c_\parallel J_e\). This is a nonzero rotation. Both \(\varphi,F\) are therefore exactly axisymmetric. For \(F\) use its zero mean in (25).

The remaining axial \(\ell=1\) conformal freedom is harmless. Let \(M_t(\theta,\phi)=(\Theta_t(\theta),\phi)\) be the Möbius boost defined by
\[
 \log\tan(\Theta_t/2)=\log\tan(\theta/2)+t.
\]
It is smooth at the poles, with \(M_t^*q=(\sin\Theta_t/\sin\theta)^2q\). The new conformal logarithm is \(\widetilde\varphi=\varphi\circ M_t+\log(\sin\Theta_t/\sin\theta)\). Its derivative in the \(t\) direction at \(t=0\) is \(\cos\theta+O_\gamma(\epsilon)\). The scalar implicit function theorem or the mean value bound gives \(t=O_\gamma(\epsilon)\) making its projection on \(\cos\theta\) zero. No other \(\ell=1\) modes occur. The new Gauss curvature still differs from one by \(O_\gamma(\epsilon^2)\), so the conformal curvature equation and elliptic inversion on the complement of \(\ell=1\) give \(\widetilde\varphi=O_\gamma(\epsilon^2)\) to the desired high order.

Under this boost the meridional component of \(B\) remains an axial gradient of size \(O_\gamma(\epsilon^2)\). The azimuthal part becomes exactly
\[
 \epsilon\,\beta(\Theta_t(\theta))\partial_\phi
  =\epsilon\left(t+\int_{\pi/2}^\theta
                      \frac{a(\Theta_t(x))}{\sin x}\,dx\right)\partial_\phi .
\]
Here we used \(\Theta_t'=\sin\Theta_t/\sin\theta\) and that \(a=1\) on a neighborhood of \(\pi/2\). The new profile \(a\circ\Theta_t\) still equals zero and one on all required ranges by the strict initial margins, and has the stated derivative bounds. The offset is \(O_\gamma(\epsilon)\) for the fixed cutoff parameter. If constants are required uniformly in \(\gamma\), this particular offset estimate is only asserted for the chosen fixed \(\gamma\). The remaining divergence-free error of RSR Definition 4.4 is exactly zero. Thus \(W_0=1,\kappa=2P_0\) and the boosted \(g_0,B\) obey the regular-tuple conditions of RSR Definition 4.5 at the chosen fixed parameters, including arbitrary finite azimuthal smallness. To check the remaining hierarchy take \(N_1,N_2\) in SR sufficiently above the target \(N_0\) of RSR, then take \(\epsilon\) sufficiently small that the constants depending on the fixed \(\gamma\) fit the indicated \(\epsilon^{2-\delta}\) bound and \(\epsilon^{\delta/500}\gamma^{-200}\ll1\). Nothing here invokes the incompatible \(-1/2\) and doubled-divergence terms of the later RSR data displays.

The direct shear argument of §§b–d also applies in this optional case. Before the boost (25) has the exact axial form with \(c_\epsilon=0\) and an \(O_\gamma(\epsilon^2)\) meridional term. Thus (4)–(6), (12) and all subsequent estimates apply there. A fixed smooth angular change preserves the resulting estimates up to the finite order reserve. In the vertex marking one undoes the fixed sphere diffeomorphism on both sides. The marked direction sphere in §e remains the original one.

**Status distinction.** This last §f uses the *conclusions* of the two external compatibility propositions. It is not a proof of their iteration from scratch. In particular, extracting a convergent subsequence of an iterative sequence alone does not justify replacing the preceding iterate by the same limit. The construction in §§a–e does not need that additional input or any such inference. It produces exact SR self-similar interiors with the twist and mass of (8)–(9), the geometric RSR frozen profile, and compatible near exteriors with the indicated free data. A claim applying to every instance of an abstract RSR/SR existence theorem would need further specification of its construction.

