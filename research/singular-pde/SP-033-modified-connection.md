# SP-033. A modified angular connection for the incoming Weyl current

**Status.** A second conditional nonlinear observability estimate. This version does not differentiate the outgoing shear or the non-affinity angularly and does not use an angular elliptic inverse divergence bound on the spacetime slab. It trades those assumptions for a scalar Sobolev bound and specified angular coefficients of the torsion, lapse, expansion and curvature. As in SP-031 no upper bound on the incoming shear or extreme Weyl curvature is assumed. This result applies to the spacetime part of the argument independently of the cone inequalities SP-029 and SP-032.

## Transported spin connection

Use exactly the spacetime notation of SP-031. Transport a local oriented orthonormal frame $e_1,e_2$ on the spheres by $\nabla_L^{\rm screen}e_j=0$. In particular $\nabla_L e_j=z_j L$. Write $\omega(V)=\langle\nabla_V e_1,e_2\rangle$ on angular tangent vectors. Use the convention $({}^*\xi)_1=\xi_2$, $({}^*\xi)_2=-\xi_1$ in this frame. The connection satisfies
\[
 D\omega={}^*(\operatorname{div}\chi-d\theta)
         ={}^*(D\eta-\theta z).                                  \tag{33.1}
\]
Indeed, test on $[L,V]=0$. Then
\[
 (D\omega)(V)=\langle R(L,V)e_1,e_2\rangle
                   +z_1\chi_{V2}-z_2\chi_{V1}
             =(\nabla_1\chi)_{2V}-(\nabla_2\chi)_{1V}.
\]
The second equality is outgoing Codazzi, including the two torsion terms which cancel the displayed products. The last expression equals the first right side of (33.1), as seen in the two frame components. The torsion equation in the normalization of Cz §2 is $Dz=-\operatorname{div}\chi+d\theta-\theta z+d\kappa$. Since $\eta=d\ell-z$ and $L\ell=\kappa$, the second equality follows.

Set
\[
 \omega^\sharp=\omega-{}^*\eta,\qquad
 D\omega^\sharp=-(D{}^*)\eta-\theta{}^*z.                       \tag{33.2}
\]
Here $D{}^*$ is the variation of the Hodge operation on one-forms, so $|D{}^*|\le C|X|$ by $Dg=2\chi$ and conformal invariance. Thus the variation in (33.2) contains only undifferentiated coefficients. The choice of local transported frame causes no ambiguity because frame changes are rotations fixed along $L$ and $\omega^\sharp$ transforms as a connection.

For a symmetric trace-free two-tensor represented by the two components $(W_{11},W_{12})$ in this frame, set $\mathfrak J(w_1,w_2)=(-2w_2,2w_1)$. This is skew and parallel for the induced spin connection, and $\nabla=d+\omega\,\mathfrak J$ on those components. Use the metric connection
\[
 \nabla^\sharp=\nabla-\Gamma,\qquad
 \Gamma={}^*\eta\,\mathfrak J .
\]
In particular $\operatorname{div}\Gamma=(\operatorname{curl}\eta)\mathfrak J=-(\operatorname{curl}z)\mathfrak J$. This identity is what avoids a general first derivative of $\eta$ in the integration by parts below.

## Assumptions and energy

Fix $p>2$ and $p_*=2p/(p-2)$. Assume the uniform scalar Sobolev inequality $H^1\hookrightarrow L^{p_*}$ on each cut. Assume the lapse and inverse lapse, initial areas and positive part $T(0)^+$ are uniformly bounded on the slab of SP-031. Use the half slab $0\le u\le U/2$. Introduce
\[
 \begin{split}
 H(v)&\ge 1+\sup_u\big(\|\chi,\kappa\|_\infty+\|d\theta\|_p
           +\|X\|_\infty\|\eta\|_\infty+
                 \|\theta\|_\infty\|z\|_\infty\big),\\
 Q(u,v)&=1+\|z,\eta\|_\infty^2+
                  \|\nabla z,\Delta\ell,K_g,\rho,\sigma\|_p,\\
 F(u)&=\sup_v Q(u,v)^2/H(v).
 \end{split}
\]
Assume
\[
 \int_a^b H(v)dv+\int_0^{U/2}F(u)du+
   \int_0^{U/2}\int_a^b H(v)^{-1}\|dT\|_2^2\,dv\,du\le M.       \tag{33.3}
\]
Assume $A=0$ on $v=b$ over this half slab, or the bounded terminal dual energy stated below.

On each sphere define a coercive form on the trace-free bundle and a linear functional by
\[
 R(P,V)=\int e^{3\ell}
    (\langle\nabla^\sharp P,\nabla^\sharp V\rangle+\langle P,V\rangle),
 \qquad
 \mathcal A(V)=\int e^{2\ell}\langle A,V\rangle .
\]
Let $P$ solve $R(P,V)=\mathcal A(V)$ for all test tensors $V$. This $P$ is a two-tensor, different from the one-form in SP-031. Smooth existence and uniqueness follow by the positive elliptic operator on the sphere. Write
\[
 f=R(P,P),\qquad e=\int|W|^2 .
\]
By the scalar Sobolev inequality and $|d|P||\le|\nabla^\sharp P|$,
\[
 \|P\|_2+\|\nabla^\sharp P\|_2+\|P\|_{p_*}\le C f^{1/2}.         \tag{33.4}
\]
This uses no bound on a change of local angular frame. The conclusion is
\[
 \sup_{0\le u\le U/4}\int_a^b e(u,v)\,dv+
        \int_0^{U/4}\int_a^b H(v) f(u,v)\,dv\,du\le C.           \tag{33.5}
\]
A bounded $\int_0^{U/2} f(u,b)du$ suffices in place of vanishing $A(u,b)$. The constants have the dependencies in SP-031 with the present modified assumptions.

## Variation of the energy

In the transported frame write a dot on a form or functional for variation along $L$ with its tensor arguments parallel. The definition of $P$ gives
\[
 \partial_v f=2\dot{\mathcal A}(P)-\dot R(P,P).
\]
The tensor fiber inner product is constant in this frame. Variation of $e^{3\ell}$, area, inverse angular metric and (33.2) gives
\[
 |\dot R(P,P)|\le C H(v) f .                                    \tag{33.6}
\]
Indeed the two derivative arguments vary only by $(D\omega^\sharp)\mathfrak J P$ when the angular coordinate variations are taken to commute with $L$. No second derivative of $P$ is involved.

The projected Bianchi equation from (31.7) is
\[
 \nabla_L^{\rm screen} A=-(\theta/2+2\kappa)A+\mathcal B,\qquad
 \mathcal B=-\mathcal D B-5z\widehat\otimes B-3\rho W+3\sigma{}^*W .
\]
The shift from $\theta/2$ in the Lie equation to $-\theta/2$ here is the trace-free part of the two $\chi$ index terms. In dimension two the trace-free anticommutator of two trace-free symmetric tensors vanishes. Thus
\[
 \dot{\mathcal A}(P)=R(P,\theta P/2)
                        +\int e^{2\ell}\mathcal B:P.            \tag{33.7}
\]
The scalar term is bounded by $C H(v)f$ by (33.4) and the product rule. The non-affinity term has canceled against the derivative of $e^{2\ell}$.

## Matching the leading angular operator

Codazzi and $\mathcal D\operatorname{div}W=\Delta W-2K_g W$ give
\[
 \begin{split}
 \mathcal B={}&-\Delta W+2K_g W
  +\tfrac12\mathcal D(dT)-\mathcal D(W\cdot z)
      +\tfrac12\mathcal D(Tz)\\
 &-5z\widehat\otimes B-3\rho W+3\sigma{}^*W .
 \end{split}                                                     \tag{33.8}
\]
Here $\Delta=\nabla^i\nabla_i$ on tensors. The displayed divergence identity follows by the two-dimensional Ricci commutator, or equivalently by polarization of $\int (|\nabla W|^2+2K_g|W|^2)=2\int|\operatorname{div}W|^2$.

The following leading comparison uses only the coefficients in (33.3):
\[
 \left|\int e^{2\ell}P:(-\Delta W)-\int e^\ell A:W\right|
       \le C Q(u,v) f^{1/2}\|W\|_2.                            \tag{33.9}
\]
To see it, write $\int e^\ell A:W=R(P,e^{-\ell}W)$. Expand that form, using $\nabla^\sharp=\nabla-\Gamma$. After one integration by parts in the rough Laplacian, the difference on the left before absolute value is exactly
\[
 \int e^{2\ell}\left\{
   \langle(2d\ell+\Gamma)P,\nabla W\rangle
  +\langle\nabla^\sharp P,(\Gamma+d\ell)W\rangle-P:W\right\}.
\]
Integrate the remaining derivative on $W$ by parts. The zeroth-order coefficients produced are bounded in absolute value by
\[
 C\big(1+|z|^2+|\eta|^2+|\Delta\ell|+|\operatorname{curl}z|\big),
\]
using $d\ell=z+\eta$ and $\operatorname{div}\Gamma=-(\operatorname{curl}z)\mathfrak J$. The first-order coefficients multiplying $\nabla^\sharp P$ are bounded by $C(|z|+|\eta|)$. Estimate (33.4) gives (33.9).

For the remaining terms the following weighted divergence cancellation is useful:
\[
 e^{-2\ell}\operatorname{div}(e^{2\ell}P)
     =\operatorname{div}^\sharp P+2P\cdot z .                   \tag{33.10a}
\]
Here $\operatorname{div}^\sharp$ contracts the derivative $\nabla^\sharp$ in the angular index. Indeed $\sum_i(\Gamma_i P)_{ij}=-2(P\cdot\eta)_j$, by the definition of $\mathfrak J$ and $({}^*\eta)_1=\eta_2$, $({}^*\eta)_2=-\eta_1$. Now use $d\ell=z+\eta$. This sign is significant.

Integrate each outer $\mathcal D$ in (33.8) onto $e^{2\ell}P$ and use (33.10a). The contribution of $\mathcal D(dT)/2$ and the $-dT/2$ part of $B$ in $-5z\widehat\otimes B$ is
\[
 \int e^{2\ell}
   \big(-\langle\operatorname{div}^\sharp P,dT\rangle+3P(z,dT)\big).
\]
Integrate the second term by parts in $T$, which requires only $\nabla z$ and the weighted divergence (33.10a). The first term costs $C f^{1/2}\|dT\|_2$ without a torsion factor. In the other parts of $z\widehat\otimes B$ integrate the derivative of $W$ from Codazzi onto $z,e^{2\ell},P$. All curvature multipliers are handled by Hölder with $(p,p_*,2)$. With $t_0=\|T\|_2$ the precise result is
\[
 \left|\int e^{2\ell}P:\mathcal B-\int e^\ell A:W\right|
 \le C f^{1/2}
       \left\{Q(u,v)(\|W\|_2+t_0)+\|dT\|_2\right\}.            \tag{33.10}
\]

## Propagation

As in SP-031,
\[
 \partial_u e=\int\Omega^2(-T|W|^2-2 W:A).
\]
Since $e^\ell=\Omega^2$, (33.6)–(33.10) cancel the extreme curvature term, giving
\[
 \partial_u e+\partial_v f\ge
   -C_1 H(v) f-C_1(1+F(u))e-C_1 F(u)
       -C_1 H(v)^{-1}\|dT\|_2^2 .
\]
Here $T$ and the areas are bounded by the half-slab Raychaudhuri argument in SP-031. The integration in (31.14) now proves (33.5), using (33.3). This finishes the proof under the stated coefficient conditions.

**Comparison with SP-031.** The new argument removes $\nabla X,d\kappa$ from the coefficients and has no conformal Killing projection. Its extra costs are a lapse Laplacian and Gauss curvature. The initial-cone mass implication follows from SP-029 when $\epsilon^2\|K_c(0)\|_1\to0$ and the endpoint terms are controlled. Alternatively SP-032 applies if the milder initial angular integrals in that lemma are separately known. The current itself does not imply that the assumptions of either cone lemma hold on its initial face.
