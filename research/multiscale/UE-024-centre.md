## UE-024. Detecting the axis from the marked germ

We need a fact for identifying a second realization of the same data. Use the estimates and raw projections of GC-023 or the replacement GC-037. The two direct constructions have these inputs by GC-027k and MS-7e. In the actual unit vertex tetrad the magnetic Weyl tensor satisfies
\[
        |B_{\rm mag}(\mathbf e_3,\mathbf e_3)|(p(1))\ge c_\gamma\epsilon
\]
for all sufficiently small positive amplitudes at fixed shape, orders and estimate constants. Here \(\mathbf e_3\) is the specified axis in the sphere of directions. Either time orientation gives the same absolute value. By homothety the bound acquires a factor \(\rho^{-2}\) at \(p(\rho)\). No symmetry of the open interior or comparison of the rough cuts is used.

**Moment in the raw chart.** Use old \(u,v,\omega\), \(r=-u,\ x=-v/r=-\lambda\), and \(F=r^2\Omega^2\underline\alpha\) in the GC-010 unit screen \(r^{-1}U\), with the positive isometry at zero. Here \(U\) denotes the screen isometry and \(J=\mathbf e_3\times\omega=\partial_\phi\). At \(r=1\), GC-017 (4),(8) and GC-037 give
\[
 F_0=\tfrac12\epsilon S_q(\beta J)+O_\gamma(\epsilon^2)
\]
in these same original directions. The free rotation \(c_\epsilon J\) is killed by \(S_q\). In GC-037 the \(O_\gamma(\epsilon)\) diffeomorphism acts on the smooth leading profile with error \(O_\gamma(\epsilon^2)\) after including the amplitude. No such angle map is extended through the axis.

For the interior half of GC-011 (4) use \(e=O(E)\) with \(E\lesssim_\gamma\epsilon\) as above, giving
\[
                \|F-F_0\|_{C^0}\le C E x^{.90}.
\]
Indeed GC-023 gives the raw increments for \(g,B,P\) after subtraction of flat increments with \(O(E x^{1-})\), including angular derivatives and \(T=x\partial_x\), and deviations of \(m,X\) with \(O(E x^{0-})\). Integrate \(VU=-mUX\) for \(U\), then use GC-011 (3) for \(Y\). The same increment bound holds for the incoming spin \(\mathfrak c\). Explicitly, in the normalized cut metric,
\[
 U\mathfrak c=\nabla^q_B U-(\nabla^q B)U+
                 \tfrac12(g^{-1}\mathcal L_B g)U.
\]
This follows by commuting \(D_B\) with angular vectors and differentiating \(r^{-1}U\), since \(TU=-\lambda mUX\) cancels the last term of (3). Hence \(F=-\mathcal{D}Y-Y-Y^2-4PY\) has the stated increment, with zero flat part. The loss .10 is allotted before taking the amplitude small.

Put \(z=-\omega_3,\ P_{\rm test}=S_q(zJ)=dz\otimes J^\flat+J^\flat\otimes dz\). The off-diagonal entries of \(S_q(\beta J)\) and \(P_{\rm test}\) in the polar round unit frame are \(a(\theta)\) and \(\sin^2\theta\), respectively. The factor two from contraction cancels the half above. Thus
\[
 I_\epsilon(x)=\int_{\mathbb S^2}\langle F(x),P_{\rm test}\rangle_q\,dA_q,\qquad
 I_\epsilon(0)=\epsilon m_\gamma+O_\gamma(\epsilon^2),\quad
 m_\gamma=\int_{\mathbb S^2}a(\theta)\sin^2\theta\,dA_q>0 .
\]
Choose one fixed \(0<x_*<.10\) small enough that \(I_\epsilon(x_*)\ge\epsilon m_\gamma/2\) for all sufficiently small amplitudes.

**Common limit.** Suppose the bound fails along a sequence \(\epsilon\to0\) with absolute central component \(o(\epsilon)\). Set \(t=-u-v,\ \mathbf X=(v-u)\omega,\ z=\mathbf X/t\). Use raw Cartesian coordinates on \(.65<|z|<(1-x_*/2)/(1+x_*/2)\). On the closure of this annular range with a small margin, \(x=(1-|z|)/(1+|z|)\) stays in a compact subset of \((0,1/2)\). GC-023 conormals convert to scaled \(C^7\) deviations \(O_{x_*}(E)\) of the metric by ordinary differentiation and homogeneity. For instance \(K_*\ge12\) in the stated GC-023 reserve suffices for this local use. Inside use GC-015 steps 1–3 directly, \(y=t f(z)\), through \(|\mathbf y|/y^0<.82\). Its input is \(O(E)\) in \(W^{1,12}\) by \(12\check\delta<3\). The coordinate estimate is \(O(E)\) in \(W^{2,12}\) and \(C^1\), and the wave metric is \(O(E)\) from the model in \(C^7\) by the quantitative elliptic argument. On \(.68<|z|<.78\) the transition and inverse are \(\mathrm{Id}+O(E)\) through scaled \(C^7\) by the interior elliptic estimates for the coordinates on a slightly larger annulus. These orders exceed those needed for \(C^2_{\rm loc}\) compactness of all-lowered curvature divided by \(\epsilon\) and the flat limit of its vacuum equations. All charts have exact dilation. On compact scale intervals extract a \(C^2_{\rm loc}\) limit \(\mathcal R\) of \(\epsilon^{-1}{\rm Rm}\) with all indices down. The chart convergence identifies a single Cartesian tensor on the overlap. By exact dilation it is defined for all positive times through the required radius ratio with a margin. It is homogeneous of degree \(-2\), since the pullback curvature has weight two with four covariant slots. Applying the vacuum curvature wave identity of (S14) and dividing by \(\epsilon\) gives \(\Box_\eta\mathcal R=0\) componentwise. The quadratic term tends to zero and the connections and their first derivatives tend to the flat ones.

The actual centre in wave coordinates is \(2f(0)=(2,0)+O(E)\). Its reversed orthonormal Cartesian marking in this chart is exactly \(f(0),\,\partial_i f(0)\), within \(O(E)\) of the standard tetrad, by the \(C^1\) transition and the flat continuous axis value in GC-023. Thus a sequence with physical magnetic \(33\) component \(o(\epsilon)\) yields limiting \(B_{33}(2,0)=0\). No rate for a derivative of curvature at the missing axis in the old chart is needed.

Back at \(r=1,\ x=x_*\), \(t=1+x_*,\ |\mathbf X|=1-x_*\), the two repeated incoming slots of \(F\) are \(\Omega e_{\rm in}=\partial_u+b^A\partial_A=-(1,\omega)+O(E)\). The unit angular slots are \((0,\mathring e_i)+O_{x_*}(E)\) since \(U=(1-x_*)^{-1}\mathrm{Id}+O_{x_*}(E)\) in fixed round frames. The two minus signs cancel.

In the remaining flat calculation write \(R=|\mathbf X|\), \(E\) for the electric part and \(B\) for the magnetic part. Set
\[
 E_{ij}=\mathcal R_{i0j0},\qquad
 B_{ij}=\tfrac12\varepsilon_{ikl}\mathcal R_{klj0},\qquad
 e=\mathbf e_3,\quad \mu=e\cdot\omega,\quad p=-e+\mu\omega,\quad J=e\times\omega.
\]
The vacuum algebraic and differential Bianchi equations pass to the limit, giving symmetric trace-free \(E,B\), zero spatial divergences, \(\partial_t B_{ij}=-\varepsilon_{ikl}\partial_k E_{lj}\), and \(\mathcal R_{ijkl}=-\varepsilon_{ijp}\varepsilon_{klq}E_{pq}\). We have \(B(e,e)(2,0)=0\), hence \(B(e,e)(t,0)=0\) for every \(t>0\) by homogeneity.

Use angular means \(\mathop{\rm Avg}\) on spheres at fixed \((t,R)\) throughout the open timelike subcone. The function \(R\mathop{\rm Avg} B(e,e)\) solves the one-space-dimensional wave equation and has both value and \(R\)-derivative zero at \(R=0\). Hence it vanishes by the characteristic formula, since the triangle with endpoints \(t\pm R\) on the axis stays in \(R'/t'\le R/t\). For each ball integrate \(\mathrm{div}\,B=0\) against the vectors
\[
                 (e\cdot \mathbf X)e,\qquad \mathbf X,\qquad (e\cdot \mathbf X)^2\mathbf X .
\]
The volume contractions with their gradients are \(B(e,e),\ 0,\ 2(e\cdot \mathbf X)B(e,\mathbf X)\), respectively. The divergence theorem therefore gives, in order,
\[
         \mathop{\rm Avg}\mu B(e,\omega)=\mathop{\rm Avg} B(\omega,\omega)
           =\mathop{\rm Avg}\mu^2B(\omega,\omega)=0.
\]
Differentiate the vanishing ball integral of \(B(e,e)\) in time. The curl equation gives \(\mathop{\rm Avg} E(e,J)=0\). Integrating \(\mathrm{div}\,E=0\) against \((e\cdot \mathbf X)(e\times \mathbf X)\) gives \(\mathop{\rm Avg}\mu E(\omega,J)=0\), since its volume contraction is \(E(e,e\times \mathbf X)\) by symmetry.

Thus with \(L_0=(1,\omega)\), the limiting integrand of \(I_\epsilon(x_*)/\epsilon\) at \(t=1+x_*,\ R=1-x_*\) is twice
\[
\begin{aligned}
 \mathcal R((0,p),L_0,(0,J),L_0)
 &=2E(p,J)+B(p,p)-B(J,J)\\
 &=-2E(e,J)+2\mu E(\omega,J)+2B(e,e)
      -4\mu B(e,\omega)+(1+\mu^2)B(\omega,\omega).
\end{aligned}
\]
Use \(p\times\omega=-J,\ J\times\omega=p\) and trace-freeness. Every mean on the right vanishes, a contradiction. Thus the absolute value of the physical magnetic \(33\) component at the vertex is at least \(c_\gamma\epsilon\). \(\square\)
