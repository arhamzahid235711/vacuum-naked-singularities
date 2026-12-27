## UE-024. Detecting the axis from the marked germ

We will use the following fact to recover the location of the rough cut from the regular metric on the marked cone. For either direct prescription of GC-027, at every fixed point of the construction, in the parallel unit tetrad of MS-7e at the marked vertex \(p(1)\), the magnetic Weyl tensor satisfies
\[
        |B_{\mathrm{mag}}(\mathbf e_3,\mathbf e_3)|(p(1))
                               \ge c_\gamma\epsilon .
\]
Here \(\mathbf e_3\) is the axis of rotation. We use either time orientation since the claim is in absolute value. This holds for all sufficiently small positive amplitudes at fixed shape and orders. Homothety gives the same estimate with an additional factor \(\rho^{-2}\) at \(p(\rho)\). No comparison of two rough cuts enters.

**A moment on a fixed interior sphere.** Use reversed time and the homogeneous annulus, \(s=u/v,\ v=1\). Regard \(A_{ij}(s)=R_{iLjL}\) as a real STF tensor on the unit round sphere via the canonical parallel screen labels. It is equivalent to \(W_4\) by a fixed real-linear spin identification. Let \(z=-\omega_3=-\cos\theta,\ J=\mathbf e_3\times\omega=\partial_\phi,\ P=S_q(zJ)=dz\otimes J^\flat+J^\flat\otimes dz\). In the conformal labels \(B=\epsilon\beta J+O_\gamma(\epsilon^2)\), \(\sin\theta\,\partial_\theta\beta=a(\theta)\), for both families by GC-027h,i and MS-7e. The edge calculation in UE-014 “A nonflat positive-side cell” and \(S_{g_0}B=e^{2\varphi}S_qB\) in the unit identification give
\[
 I_\epsilon(0)=\int_{S^2}\langle A(0),P\rangle_q\,dA_q
   =\epsilon m_\gamma+O_\gamma(\epsilon^2),\qquad
 m_\gamma=\int_{S^2}a(\theta)\sin^2\theta\,dA_q>0.
\]
Indeed the two test off-diagonal entries in the polar unit frame are \(a\) and \(\sin^2\theta\). The factor two from contraction cancels the half in the Riccati formula.

For the modulus use (AR14) and (S8)–(S10) at order 4. The second equation for the last pair on the open side is
\[
 \partial_s W_4=(\bar c_m/s)X_3+\bar E_m\nabla_q W_3-T^q_{\bar m,3},
 \qquad X_3=s\partial_s W_3.
\]
The algebraic terms use only regular \(A_{\bar m}^q,B_{\bar m}=\tau/2,C_{\bar m}\) against \(W_3,W_4,W_2\) respectively. These and \(c_m/s,E_m\) are bounded in angular \(C^3\) by (S2) and the low geometry bounds. All three curvature weights are \(s^{-1/4}\), also that of \(X_3\). Thus
\[
 \|s^{-1/4}\partial_s W_4\|_{L^2_s H^3}\le C E_4\le C_\gamma\epsilon,\qquad
 \|A(s)-A(0)\|_{H^3}\le C_\gamma\epsilon s^{3/4}.
\]
Integrate first from positive \(s'\) and use the established trace. Choose a single \(0<s_*<.12\) small enough that \(I_\epsilon(s_*)\ge \epsilon m_\gamma/2\) for all such amplitudes. This avoids a possible collapse of a qualitative nonflat cell onto the front.


**Common limit and orders.** Assume failure along a sequence \(\epsilon\to0\), so the absolute central magnetic component divided by \(\epsilon\) tends to zero. On the regular subcone use the reversed Fermi chart \((t,x)\) of MS-7e with \(p(1)=(2,0)\), including \(|x|/t\le .74\). This is strictly inside the model starting cut ratio \(.86/1.14\). On \(s_*/2<s<.19\) use the homogeneous polar-to-Cartesian chart
\[
                    t=v+u,\qquad x=(v-u)\omega.
\]
The ratios \(.70<|x|/t<.73\) lie in the regular overlap \(.14<s<.19\). Identify the Fermi spatial basis by the same direction convention as \(\Theta\). On this overlap the transition is \(\mathrm{Id}+O_{\gamma,s_*}(\epsilon)\) in scaled \(C^7\) by the final two paragraphs of MS-7e. Indeed at \(v=1\) the points are precisely the rays of direction \(\Theta^{-1}\omega\) and length \(\Lambda(\omega)-s\) from \(p(1)\), with \(\Lambda-1,\Theta-\mathrm{Id}=O_\gamma(\epsilon)\) at these orders by (AR16) and MS-7e. The flat direction is \((-1,\omega)\) in reversed coordinates. For all other \(v\) use dilation. Both charts have exact dilation since a homothety preserves the affine connection, and on the centre \(\nabla F=\mathrm{Id}\) implies its differential carries the parallel tetrad to the scaled parallel tetrad.

On compact scale intervals the metric differs from the flat one by \(O_{\gamma,s_*}(\epsilon)\) in \(C^6\), and all-lowered Cartesian curvature is \(O_{\gamma,s_*}(\epsilon)\) in \(C^6\). On the inner chart this follows from (AR14) and the Fermi estimates of MS-7e, using the bounds for the covariant derivatives and the bounded chart connection. On the annulus use the MS-7e coefficient and curvature estimates away from zero, and the regular propagation from .14 to .19. For instance take \(j=48,\ i=j-3\) there, within \(8\le j\le k-8\). Seven angular and seven logarithmic derivatives with two initial losses and two for embedding use \(7+14+2+2=25<i\). Derivatives in scale are exact by homogeneity. Ordinary conversions on \(s\ge s_*/2\) have fixed constants. The regular Fermi Jacobi estimates may use (AR14) through order ten. There is no mixed high-order limit, nor a need to bound transverse derivatives on the front.

Thus \(\epsilon^{-1}\mathrm{Rm}_{\alpha\beta\mu\nu}\) has a subsequential \(C^5_{\rm loc}\) limit \(\mathcal R\) in the flat Cartesian charts, agreeing on the overlap by the transition estimates. Work first on a compact range about \(t=2\), then dilate. This defines a single limit through \(|x|/t=(1-s_*)/(1+s_*)\) and a margin. It has degree \(-2\) since the curvature pullback has weight two and there are four covariant slots. The vacuum curvature wave identity used in (S14), divided by \(\epsilon\), gives \(\Box_\eta\mathcal R=0\) componentwise. The quadratic source tends to zero and the connection and its first derivatives tend to the flat Cartesian ones.


In the limiting coordinates set
\[
 E_{ij}=\mathcal R_{i0j0},\qquad
 B_{ij}=\tfrac12\varepsilon_{ikl}\mathcal R_{klj0},\qquad
 e=\mathbf e_3,\quad \mu=e\cdot\omega,\quad p=-e+\mu\omega,\quad J=e\times\omega.
\]
Here \(B\) denotes magnetic curvature, distinct from the boundary shift. The vacuum algebraic and differential Bianchi equations pass to the limit, giving symmetric trace-free \(E,B\), zero spatial divergences, \(\partial_t B_{ij}=-\varepsilon_{ikl}\partial_k E_{lj}\), and \(\mathcal R_{ijkl}=-\varepsilon_{ijp}\varepsilon_{klq}E_{pq}\). By the assumption of failure and the tetrad normalization, \(B(e,e)(2,0)=0\), hence \(B(e,e)(t,0)=0\) for every \(t>0\) by homogeneity.

Use angular means \(\mathop{\rm Avg}\) on spheres at fixed \((t,r)\) throughout the open timelike subcone. The function \(r\mathop{\rm Avg} B(e,e)\) solves the one-space-dimensional wave equation and has both value and \(r\)-derivative zero at \(r=0\). Hence it vanishes by the characteristic formula, since the triangle with endpoints \(t\pm r\) on the axis stays in \(r'/t'\le r/t\). For each ball integrate \(\mathrm{div}\,B=0\) against the vectors
\[
                 (e\cdot x)e,\qquad x,\qquad (e\cdot x)^2x .
\]
The volume contractions with their gradients are \(B(e,e),\ 0,\ 2(e\cdot x)B(e,x)\), respectively. The divergence theorem therefore gives, in order,
\[
         \mathop{\rm Avg}\mu B(e,\omega)=\mathop{\rm Avg} B(\omega,\omega)
           =\mathop{\rm Avg}\mu^2B(\omega,\omega)=0.
\]
Differentiate the vanishing ball integral of \(B(e,e)\) in time. The curl equation gives \(\mathop{\rm Avg} E(e,J)=0\). Integrating \(\mathrm{div}\,E=0\) against \((e\cdot x)(e\times x)\) gives \(\mathop{\rm Avg}\mu E(\omega,J)=0\), since its volume contraction is \(E(e,e\times x)\) by symmetry.

But writing \(L_0=(1,\omega)\), the limiting integrand of \(I_\epsilon(s_*)/\epsilon\) at \(t=1+s_*,r=1-s_*\) is twice
\[
\begin{aligned}
 \mathcal R((0,p),L_0,(0,J),L_0)
 &=2E(p,J)+B(p,p)-B(J,J)\\
 &=-2E(e,J)+2\mu E(\omega,J)+2B(e,e)
      -4\mu B(e,\omega)+(1+\mu^2)B(\omega,\omega).
\end{aligned}
\]
Use \(p\times\omega=-J,\ J\times\omega=p\) and trace-freeness. Every mean on the right vanishes, a contradiction. Thus the absolute value of the physical magnetic \(33\) component at the vertex is at least \(c_\gamma\epsilon\). \(\square\)
