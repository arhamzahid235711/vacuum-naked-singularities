# White-horizon experiment and obstructions

**Status.** These are constraints and conditional obstructions. The spacetime continuation to a white horizon is not proved. The notation is that of SP-021 in luminosity gauge on a fixed normalized radial annulus $a\le r\le b$, $a>0$, $g=r^2 c$, $\det c=\det q$, $\theta=2/r$.

## SP-026. Mass gain forces large inward geometry

Let $h=c'/2$ so $\kappa=r|h|_c^2/2$, and let $W=N-Tr^2c/2$. Angular pairings below are by $c$ with fixed volume form $d\mu_q$. For any such smooth vacuum cone,
\[
 \begin{split}
 \partial_r\!\left[r^4\int (|z|^2-h:W+\kappa r^2T)\right]
  = r^4\int \big[&
 -\big(h'+(5/r-\kappa)h\big):W\\
 &+r^2T(\kappa'+5\kappa/r-\kappa^2)\\
 &-4h(z,z)+2\kappa |z|^2-2\kappa K_c\big].
 \end{split}                                                    \tag{8}
\]
This identity is nonlinear and requires no perturbative expansion.

**Derivation.** In these variables the trace-free incoming equation and torsion constraint are
\[
 (W')^{\rm tf}=(1/r-\kappa)W-\tfrac12Tr^2 h+
                      \mathcal D_c z+2(z\otimes z)^{\rm tf},
 \qquad
 z'=-2z/r-\operatorname{div}_c h+d\kappa .
\]
Consequently, writing $Z(r)=\int |z|_c^2$ and integrating by parts on the sphere,
\[
 Z'+4Z/r=\int[-2h(z,z)+h:\mathcal D_c z-2\kappa\operatorname{div}_c z]
 =\int[h:W'-(1/r-\kappa)h:W+r\kappa T
            -4h(z,z)-2\kappa\operatorname{div}_c z].              \tag{9}
\]
The identity $(h:W)'=h':W+h:W'$ holds here because both inverse-metric derivative corrections together are $-4\operatorname{tr}(h^2W)=0$ by the two-dimensional trace-free square identity in mixed components. Substitute
\[
 2\operatorname{div}_c z=(r^2 T)'+\kappa r^2T-2|z|^2+2K_c
\]
in (9), then move the two radial derivatives of mixed expressions to the left. This proves (8).

**Consequence with radial derivative control.** Write $\delta=\|h\|_\infty+\|h'\|_\infty\le1$, and $\mathfrak W_1=\int_a^b\int |W|_c$, $\mathfrak T_1=\int_a^b\int |T|$, $\mathfrak K_1=\int_a^b\int |K_c|$. Suppose $h(a)=0$. Then
\[
 \int_a^b Z(r)\,dr
 \le C_{a,b}\left[Z(a)+\delta\mathfrak W_1+
                   \delta^2(\mathfrak T_1+\mathfrak K_1)\right].  \tag{10}
\]
Indeed $|\kappa|+|\kappa'|\le C_{a,b}\delta^2$ pointwise, so integration of (8) from $a$ to $r$ bounds $Z(r)$ by the right hand side plus $C(\delta\int|W(r)|+\delta^2\int|T(r)|)+C\delta\int_a^r Z$. Integrate once more and use the integral form of Grönwall. The mass formula (3) then gives
\[
 \frac{|m_H(b)-m_H(a)|}{L}
 \le C_{a,b}\left[Z(a)+\delta\mathfrak W_1+
                   \delta^2(\mathfrak T_1+\mathfrak K_1)\right].  \tag{11}
\]
In particular the differential-rotation examples of SP-024 with fixed radial profiles, $N\to\infty$ and $L$ sufficiently large, have $\delta=O(N^{-1})$, $\mathfrak T_1+\mathfrak K_1=O(1)$ and $Z(a)=O(L^{-4})$. Their normalized mass increase is bounded below by a positive constant. Thus $\mathfrak W_1\gtrsim N$ along these examples. A small control of the first angular values of the conformal metric alone does not remedy this growth.

**Consequence without radial derivative control.** From (9) itself and Grönwall, writing now $\delta=\|h\|_\infty\le1$,
\[
 \sup_{r\in[a,b]} Z(r)
 \le C_{a,b}\left[Z(a)+\delta\!\int_a^b\!\!\int(|W'|+|W|)
              +\delta^2\!\int_a^b\!\!\int(|T|+|\operatorname{div}_c z|)\right].
                                                                    \tag{12}
\]
This covers a complementary regularity regime. In particular a uniform bound on the indicated spacetime geometry in normalized units along the initial cone precludes any order-one mass gain in the strong optical topology with $v|\Delta S|\to0$ on a fixed factor annulus. Neither (11) nor (12) excludes examples with unbounded transverse geometry.

## SP-027. What a white-horizon crossing would require

Take a spherical Schwarzschild exterior of horizon radius $R$, with retarded Eddington–Finkelstein metric
\[
 -D\,du^2-2\,du\,d\rho+\rho^2q,\qquad D=1-R/\rho .
\]
The outgoing radial generator $l=\partial_\rho$ is affine with unit area slope. Its partner is $\bar l=2\partial_u-D\partial_\rho$. At the past horizon $\rho=R$ one has $T=W=z=A=0$ and $\theta=2/R$. Along that horizon re-normalize $\bar l$ to be affine, keeping its velocity fixed at the crossing. The paired outgoing expansion evolves by $\partial_w\theta=-2/R^2$ since the intrinsic radius is fixed, the ingoing expansion and torsion vanish, and the normal pairing is $-2$. One may derive this equation by reversing the two null directions in the traced hierarchy. It reaches the bifurcation value zero only after parameter $w=R$. For outgoing slope $a_0>0$ in the same physical units the distance is $a_0 R$. Thus there is no gain by constant boosting if the escaping sheet's actual normalization remains fixed. Equivalently $\bar l|_{\rho=R}=2\partial_u$ obeys $\nabla_{\bar l}\bar l=-\bar l/R$ and its affine parameter to $u=+\infty$ has total length $R$ in the unit-slope normalization.

The incoming segment from that cut to bifurcation is to the future of the initial cone. In the quadrant consisting of the cone interior up to the cut and the incoming segment, the latter is a *future* boundary and the former a *past* boundary. A two-face forward theorem prescribes an incoming ray and the outgoing ray continuing **outwards** from its past endpoint. It cannot independently prescribe the incoming ray and the outgoing data to the past of that endpoint within the same development from a regular marked vertex. Matching any finite number of jets at the crossing is necessary and does not resolve this mixed problem. In a backward setup from the bifurcation sphere one must solve over a macroscopic width, generate the earlier outgoing cone simultaneously, and retain control of its singularity-side continuation. The obstruction (11) shows that the explicit high angular rotations require unbounded incoming geometry on that earlier cone. In particular no uniform-width conclusion follows from the compact smooth strip theorem with bounded normalized input estimates.


## SP-028. Linear observability in a model past strip

This lemma is for an exact linear model only. It illustrates why the mixed orientation in SP-027 matters even when the angular terms are highly oscillatory. Take $x,y$ increasing in the two past null directions in a rectangle $0\le x\le\tau$, $0\le y\le Y$, with $\tau>0$ fixed in normalized units. For smooth functions on this rectangle let
\[
 \psi_{xy}+N^2\psi=0,\qquad \psi(x,0)=0,\qquad
 p=\partial_y\psi,\quad q=N\psi,\quad b=\partial_x\psi,\quad d=N^{-1}\partial_x^2\psi .
\]
Here $N>0$ is any angular frequency. More generally use a positive self-adjoint angular operator in place of $N$ and sum the component estimates. The initial $p$ at $x=0$ represents data on the past-directed outgoing branch from the bifurcation sphere, the zero boundary at $y=0$ the absence of any nonspherical shear on an incoming horizon, and $p(\tau,\cdot)$ the earlier outgoing shear to be kept small. Then
\[
 \int_0^Y |b(\tau,y)|^2dy
   \le \frac{2eY^2}{\tau^2}\int_0^Y |p(0,y)|^2dy ,
\]
and for $0<Y_0<Y$,
\[
 \int_0^{Y_0}|q(\tau,y)|^2dy
 \le \frac{2\sqrt{2e}\,Y^2}{\tau(Y-Y_0)}
        \|p(\tau)\|_{L^2(0,Y)}\|p(0)\|_{L^2(0,Y)} .              \tag{13}
\]
None of these estimates deteriorates with angular frequency.

**Proof.** The three exact conservation laws are
\[
 \partial_x |p|^2+\partial_y|q|^2=0,\quad
 \partial_x |q|^2+\partial_y|b|^2=0,\quad
 \partial_x |b|^2+\partial_y|d|^2=0 .
\]
For a self-adjoint angular operator these hold after angular integration. The values $q,b,d$ at $y=0$ are zero. With weight $\exp(-y/Y)$, let $E,Q,B$ denote the weighted $y$ integrals of the squares of $p,q,b$. Then $E'\le-Q/Y$, $Q'\le-B/Y$, $B'\le0$. Integrating twice gives $E(0)\ge\tau^2 B(\tau)/(2Y^2)$, proving the first bound. For the second integrate $N^2\psi=-\partial_y b$ against $(Y-y)\psi$ at $x=\tau$. Boundary terms vanish because $\psi(\tau,0)=0$ and the weight vanishes at $Y$. Thus
\[
 (Y-Y_0)\int_0^{Y_0}|q|^2\le
 \int_0^Y ((Y-y)p-\psi)b
 \le 2Y\|p(\tau)\|_2\|b(\tau)\|_2,
\]
using the elementary $\|\psi\|_2\le Y\|p\|_2$ from the zero initial value. Combine with the first bound. This proves (13).

In particular bounded $p(0)$ and $p(\tau)\to0$ force vanishing angular-gradient energy on each shorter interval. At the level of this model the large torsion mechanism of SP-024 cannot be obtained with both a macroscopic width and bounded outgoing data at the other side. Extending such an estimate to the full nonlinear vacuum system requires cancellation of deformation, lapse and curvature errors without assuming the very transverse controls that SP-026 shows must diverge. No such nonlinear estimate is claimed here.

