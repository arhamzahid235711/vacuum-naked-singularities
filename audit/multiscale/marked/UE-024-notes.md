# UE-024. A detected finite vertex jet

**Claim.** For either direct GC-027 family and every fixed point, in the parallel unit frame at the marked centre \(p(1)\),
\[
             \sum_{j=0}^4|\nabla^j\mathrm{Rm}|(p(1))
                   \ge c_\gamma\epsilon
\]
for all sufficiently small positive amplitudes at fixed shape and orders. The norms are Euclidean component norms. Homothety gives the corresponding bound with factors \(\sigma^{2+j}\) at \(p(\sigma)\). This supplies the curvature input for excluding a nonaxial Lorentz symmetry of *any* true marked germ if the algebraic reduction to vanishing jets is used. No comparison of the two rough cuts enters.

**A moment on a fixed interior sphere.** Use reversed time and the homogeneous annulus, \(s=u/v,\ v=1\). Regard \(A_{ij}(s)=R_{iLjL}\) as a real STF tensor on the unit round sphere via the canonical parallel screen labels. It is equivalent to \(W_4\) by a fixed real-linear spin identification. Let \(z=-\omega_3=-\cos\theta,\ J=\mathbf e_3\times\omega=\partial_\phi,\ P=S_q(zJ)=dz\otimes J^\flat+J^\flat\otimes dz\). In the conformal labels \(B=\epsilon\beta J+O_\gamma(\epsilon^2)\), \(\sin\theta\,\partial_\theta\beta=a(\theta)\), for both families by GC-027h,i and MS-7e. The edge calculation in UE-014 “A nonflat positive-side cell” and \(S_{g_0}B=e^{2\varphi}S_qB\) in the unit identification give
\[
 I_\epsilon(0)=\int_{S^2}\langle A(0),P\rangle_q\,dA_q
   =\epsilon m_\gamma+O_\gamma(\epsilon^2),\qquad
 m_\gamma=\int_{S^2}a(\theta)\sin^2\theta\,dA_q>0.
\]
Indeed the two test off-diagonal entries in the polar unit frame are \(a\) and \(\sin^2\theta\). The factor two from contraction cancels the half in the Riccati formula.

For the modulus use (AR14) and (S8)–(S10) at order 4. The last second row on the open side is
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


**Common limit and orders.** Assume failure along a sequence \(\epsilon\to0\), so the sum of four-jet norms divided by \(\epsilon\) tends to zero. On the regular subcone use the reversed Fermi chart \((t,x)\) of MS-7e with \(p(1)=(2,0)\), including \(|x|/t\le .74\). This is strictly inside the model starting cut ratio \(.86/1.14\). On \(s_*/2<s<.19\) use the homogeneous polar-to-Cartesian chart
\[
                    t=v+u,\qquad x=(v-u)\omega.
\]
The ratios \(.70<|x|/t<.73\) lie in the regular overlap \(.14<s<.19\). Identify the Fermi spatial basis by the same direction convention as \(\Theta\). On this overlap the transition is \(\mathrm{Id}+O_{\gamma,s_*}(\epsilon)\) in scaled \(C^7\) by the final two paragraphs of MS-7e. Indeed at \(v=1\) the points are precisely the rays of direction \(\Theta^{-1}\omega\) and length \(\Lambda(\omega)-s\) from \(p(1)\), with \(\Lambda-1,\Theta-\mathrm{Id}=O_\gamma(\epsilon)\) at these orders by (AR16) and MS-7e. The flat direction is \((-1,\omega)\) in reversed coordinates. For all other \(v\) use dilation. Both charts have exact dilation since a homothety preserves the affine connection, and on the centre \(\nabla F=\mathrm{Id}\) implies its differential carries the parallel tetrad to the scaled parallel tetrad.

On compact scale intervals the metric differs from the flat one by \(O_{\gamma,s_*}(\epsilon)\) in \(C^6\), and all-lowered Cartesian curvature is \(O_{\gamma,s_*}(\epsilon)\) in \(C^6\). On the inner chart this follows from (AR14) and the Fermi estimates of MS-7e, using the bounds for the covariant derivatives and the bounded chart connection. On the annulus use the MS-7e coefficient and curvature estimates away from zero, and the regular propagation from .14 to .19. For instance take \(j=48,\ i=j-3\) there, within \(8\le j\le k-8\). Seven angular and seven logarithmic derivatives with two initial losses and two for embedding use \(7+14+2+2=25<i\). Derivatives in scale are exact by homogeneity. Ordinary conversions on \(s\ge s_*/2\) have fixed constants. The regular Fermi Jacobi estimates may use (AR14) through order ten. There is no mixed high-order limit, nor a need to bound transverse derivatives on the front.

Thus \(\epsilon^{-1}\mathrm{Rm}_{\alpha\beta\mu\nu}\) has a subsequential \(C^5_{\rm loc}\) limit \(\mathcal R\) in the flat Cartesian charts, agreeing on the overlap by the transition estimates. Work first on a compact range about \(t=2\), then dilate. This defines a single limit through \(|x|/t=(1-s_*)/(1+s_*)\) and a margin. It has degree \(-2\) since the curvature pullback has weight two and there are four covariant slots. Its Cartesian derivatives through order four vanish at \((2,0)\) by the assumed small jets and the regular coordinate bounds. The vacuum curvature wave identity used in (S14), divided by \(\epsilon\), gives \(\Box_\eta\mathcal R=0\) componentwise. The quadratic source tends to zero and the connection and its first derivatives tend to the flat Cartesian ones.


**Only harmonics of orders through four are needed.** Write \(t=\rho\cosh\chi,\ |x|=\rho\sinh\chi\). A Cartesian component is \(\rho^{-2}f(\chi,\omega)\). The radial part \(-\partial_\rho^2-3\rho^{-1}\partial_\rho\) annihilates \(\rho^{-2}\), so \(f\) is hyperbolic harmonic. Each spherical harmonic coefficient \(h\) of degree \(\ell\le4\) satisfies
\[
                 (\sinh^2\chi\, h')'=\ell(\ell+1)h .
\]
At \(\rho=2\) the vanishing jets and \(C^5\) regularity give \(h=O(\chi^5)\) with bounded derivative at zero. On any closed interval through the required sphere put \(M=\sup_{\chi>0}\chi^{-5}|h|\). Integrating twice from zero and using \(\sinh\chi\ge\chi\) gives
\[
             |h(\chi)|\le\ell(\ell+1)M\,\chi^5/30.
\]
Since \(20<30\), all these coefficients vanish. This argument needs no analytic continuation.

At \(v=1,\ s=s_*\) the limiting screen and \(L\) are \((0,\mathring e_i)\) and \(L_0=(1,\omega)\). Consequently \(I_\epsilon(s_*)/\epsilon\) tends to the integral at \(t=1+s_*,\ |x|=1-s_*\) of
\[
  2\mathcal R((0,\nabla_q z),L_0,(0,J),L_0)
    = 2\mathcal R((-\omega_3,-\mathbf e_3),L_0,(0,J),L_0).
\]
Subtract \(\omega_3 L_0\) in the first slot by antisymmetry. Every Cartesian component now has a polynomial angular multiplier of degree at most four. Its integral vanishes by the preceding calculation, contradicting the fixed positive lower bound. This proves the claim uniformly over fixed points. \(\square\)


## Strengthening. The zeroth jet alone is detected

In fact \(\boxed{|\mathrm{Rm}|(p(1))\ge c_\gamma\epsilon}\). Here is a short amendment to the preceding contradiction. Suppose only that the zeroth jet is \(o(\epsilon)\). The limiting field \(\mathcal R\) vanishes on the time axis by homogeneity and satisfies the flat differential Bianchi equations, also for its left dual, by passing the vacuum equations on compact subsets. The dual equations equivalently follow from the divergence identity. In what follows the radial ODE argument is applied to a rotation average.

For a spatial vector \(a\), define the linear detector \(D_a(\mathcal R)\) by the last integral above with \(\omega_3,\mathbf e_3,J\) replaced by \(a\cdot\omega,a,a\times\omega\). This is a trace-free quadratic in \(a\). Indeed summing over \(a=\mathbf e_i\) kills the time-slot contribution by \(\omega\times\omega=0\), and contracts the symmetric spatial form \(\mathcal R(\cdot,L_0,\cdot,L_0)\) with a skew matrix. Let \(e=\mathbf e_3\), extend rotations to fix time, and use normalized rotation average
\[
 \mathcal Q_a=\int_{\mathrm{SO}(3)}(a\cdot R e)^2 R_*\mathcal R\,dR.
\]
Thus \(U_*\mathcal Q_a=\mathcal Q_{Ua}\). Each \(\mathcal Q_a\) is a flat homogeneous vacuum Weyl field vanishing on the time axis. Moreover
\[
 D_e(\mathcal Q_e)
  =\frac1{4\pi}\int_{S^2}(e\cdot b)^2D_b(\mathcal R)\,dA_b
  =\frac2{15}D_e(\mathcal R)\ne0
\]
by \(b=R^{-1}e\), rotation covariance and the elementary fourth moment of the unit sphere.

Inductively suppose all spatial jets of \(\mathcal Q_a\) of orders below \(n\) vanish on the entire axis for all \(a\), with \(1\le n\le4\). At any time there the tensors
\[
 H(a)_{i_1\ldots i_njk}
   =\partial_{i_1}\cdots\partial_{i_n}V_{j0k0},
       \qquad V=\mathcal Q_a\ \text{or}\ {}^\star\mathcal Q_a ,
\]
are fully symmetric and trace-free. Indeed the pair \(j,k\) is symmetric trace-free by the vacuum algebraic identities. Differential Bianchi exchanges the last spatial derivative with \(j\), with error a time derivative of an order \(n-1\) spatial derivative of \(V\), zero by induction. This yields all symmetries and hence all vanishing traces.

For unit \(w\), \(H(a)[w^{\otimes(n+2)}]\) is quadratic in \(a\) and invariant under simultaneous spatial rotations of \(a,w\). Rotations fixing \(w\) force the form \(c|a|^2+d(a\cdot w)^2\), with \(c,d\) independent of \(w\) by transitivity. As a function of \(w\) this is also a spherical harmonic of degree \(n+2>2\) by the STF property. Hence it vanishes, and polarization gives \(H(a)=0\). The electric and magnetic parts determine the Weyl tensor (the remaining spatial-spatial block is the signed double dual of the electric part), so the induction closes. Mixed derivatives vanish by time differentiation along the axis.

Apply the preceding hyperbolic radial ODE to \(\mathcal Q_e\). Its jets through order four vanish, forcing \(D_e(\mathcal Q_e)=0\), a contradiction. The argument uses the same chart orders and no additional estimates. \(\square\)


## Preferred shortest ending. Central magnetic component by ball identities

This replaces **everything after the compact chart passage** and in fact only needs a \(C^2_{\rm loc}\) curvature limit. In the limiting coordinates set
\[
 E_{ij}=\mathcal R_{i0j0},\qquad
 B_{ij}=\tfrac12\varepsilon_{ikl}\mathcal R_{klj0},\qquad
 e=\mathbf e_3,\quad \mu=e\cdot\omega,\quad p=-e+\mu\omega,\quad J=e\times\omega.
\]
Here \(B\) denotes magnetic curvature, distinct from the boundary shift. The vacuum algebraic and differential Bianchi equations pass to the limit, giving symmetric trace-free \(E,B\), zero spatial divergences, \(\partial_t B_{ij}=-\varepsilon_{ikl}\partial_k E_{lj}\), and \(\mathcal R_{ijkl}=-\varepsilon_{ijp}\varepsilon_{klq}E_{pq}\). Suppose just that the physical magnetic \(33\) component at the vertex is \(o(\epsilon)\). Then \(B(e,e)(t,0)=0\) for all \(t>0\) by homogeneity.

Use angular means on spheres at fixed \((t,r)\) throughout the open timelike subcone. The function \(r\fint B(e,e)\) solves the one-space-dimensional wave equation and has both value and \(r\)-derivative zero at \(r=0\). Hence it vanishes by the characteristic formula, since the triangle with endpoints \(t\pm r\) on the axis stays in \(r'/t'\le r/t\). For each ball integrate \(\mathrm{div}\,B=0\) against the vectors
\[
                 (e\cdot x)e,\qquad x,\qquad (e\cdot x)^2x .
\]
The volume contractions with their gradients are \(B(e,e),\ 0,\ 2(e\cdot x)B(e,x)\), respectively. The divergence theorem therefore gives, in order,
\[
         \fint\mu B(e,\omega)=\fint B(\omega,\omega)
           =\fint\mu^2B(\omega,\omega)=0.
\]
Differentiate the vanishing ball integral of \(B(e,e)\) in time. The curl equation gives \(\fint E(e,J)=0\). Integrating \(\mathrm{div}\,E=0\) against \((e\cdot x)(e\times x)\) gives \(\fint\mu E(\omega,J)=0\), since its volume contraction is \(E(e,e\times x)\) by symmetry.

But writing \(L_0=(1,\omega)\), the limiting integrand of \(I_\epsilon(s_*)/\epsilon\) at \(t=1+s_*,r=1-s_*\) is twice
\[
\begin{aligned}
 \mathcal R((0,p),L_0,(0,J),L_0)
 &=2E(p,J)+B(p,p)-B(J,J)\\
 &=-2E(e,J)+2\mu E(\omega,J)+2B(e,e)
      -4\mu B(e,\omega)+(1+\mu^2)B(\omega,\omega).
\end{aligned}
\]
Use \(p\times\omega=-J,\ J\times\omega=p\) and trace-freeness. Every mean on the right vanishes, a contradiction. Thus the absolute value of the physical magnetic \(33\) component at the vertex is at least \(c_\gamma\epsilon\). This directly implies the desired finite-jet obstruction. \(\square\)


**Optional normalization check.** In these conventions the argument also evaluates the first variation. Put \(C=t^2B(e,e)(t,0)\), \(A=\operatorname{arctanh}(r/t)\),
\[
 I_1=C(tA-r),\qquad I_2=C\big(t(r^2-t^2)A/2+t^2r/2-r^3/3\big).
\]
The 1+1 formula gives \(\fint B(e,e)=C/(t^2-r^2)\), with radial ball primitive \(I_1\) (omit \(4\pi\)). Also \(\partial_r I_2=r I_1\). The four remaining means, in the order \(\mu B(e,\omega),\mu^2B(\omega,\omega),E(e,J),\mu E(\omega,J)\), are \(I_1/r^3,2 I_2/r^5,-\partial_t I_1/r^2,-\partial_t I_2/r^4\), from the same integrations. Thus the limiting detector divided by \(8\pi\) is
\[
 C\left(\frac{(r-t)^3 A}{r^5}+
           \frac{4r^3+r^2t-6rt^2+3t^3}{3r^4(r+t)}\right).
\]
At \(t=1+s,\ r=1-s\) this tends to \(C/3\) as \(s\downarrow0\). Exhausting positive \(s\) by a diagonal subsequence, the uniform modulus identifies \(8\pi C/3=m_\gamma\). Hence the normalized magnetic component at the centre tends to \(3m_\gamma/(32\pi)\) in the stated reversed orientation. Only its nonvanishing is needed.

