# SP-031. Conditional nonlinear observability on a double-null slab

**Status.** An a priori theorem for smooth vacuum slabs. The estimate propagates the incoming shear in the transverse direction without any assumed bound on the incoming extreme curvature, its angular derivatives, or the size of the initial incoming shear. The price consists of explicit bounds on coefficients of the remaining equations. They are not known to follow from the marked cone topology.

## Geometry and lower energy

Use optical coordinates $(u,v,x)$ on $[0,U]\times[a,b]\times\mathbb S^2$ with $U>0$ and
\[
 {\bf g}=-4\Omega^2\,du\,dv+g_{AB}(dx^A-b^A dv)(dx^B-b^Bdv).
\]
Here $g$ denotes the induced two-metric. Use $L=\partial_v+b$, $N=\Omega^{-2}\partial_u$ so $N$ is affinely geodesic, $\langle L,N\rangle=-2$. Write $\ell=\log\Omega^2$, $\kappa=L\ell$, $\chi=\chi_L$, $X=\widehat\chi$, $\theta=\operatorname{tr}\chi$, $\underline\chi_N=W+Tg/2$, $z_i=-\langle\nabla_i L,N\rangle/2$, and $\eta=d\ell-z$. Integrals at fixed $(u,v)$ use $d\mu_g$ unless specified. Put $A_{ij}=R_{iN jN}$ and $B_i=R_{iN N L}/2$ as in Cz §2. Let $D$ be the tangential Lie derivative along $L$, so $Dg=2\chi$. Then $D$ commutes with all natural tensor identities under simultaneous variation of the metric and fields. Angular covariant differentiation is denoted by $\nabla$.

There is an exact first-order conservation law
\[
 \partial_u\int(2|z|^2-\kappa T)
       +\partial_v\int\Omega^2(|W|^2-T^2/2)=0.                  \tag{31.1}
\]
Indeed the two derivatives of $\int T$ are
\[
 \partial_v\int T=\int(2|z|^2-\kappa T)-8\pi,\qquad
 \partial_u\int T=-\int\Omega^2(|W|^2-T^2/2).
\]
The first follows from the traced cross equation, Gauss–Bonnet and the moving volume. The second follows from incoming Raychaudhuri. Commute the derivatives. In particular no estimate of a curvature product is required for this current.

The second, higher energy is the key additional step. It addresses the fact that the initial trace of $|W|^2$ is not controlled by the first integrated identity.

## Coefficients and theorem

Fix $p>2$, and let $p_*=2p/(p-2)$. On every sphere require a uniform Sobolev inequality $\|\Psi\|_{p_*}\le C\|\Psi\|_{H^1}$ for tensors and a uniform inequality
\[
 \|\Psi\|_{H^1}\le C\|\operatorname{div}_g\Psi\|_2
              \quad(\Psi\text{ symmetric and trace free}).     \tag{31.2}
\]
For example a uniform positive lower bound on $K_g$ gives (31.2) by the integrated divergence identity. A family of sphere metrics compact in $C^1$ also satisfies both estimates by elliptic stability and the absence of holomorphic quadratic differentials on the sphere. Equivalently the two bounds may simply be assumed.

Assume the lapse and inverse lapse are bounded by a fixed constant, the starting areas $\operatorname{Area}(S_{0,v})$ are uniformly bounded, and $T(0,v,x)^+$ is uniformly bounded. Suppose the terminal hypersurface $v=b$ has $A=0$ for $0\le u\le U/2$. A completely shear-free incoming horizon satisfies this condition by the trace-free Riccati equation. No other horizon identities are needed.

Define, at each sphere,
\[
 \begin{split}
 H(v)&\ge 1+\sup_{0\le u\le U/2}
   \left(\|\chi,\kappa\|_\infty+\|\nabla\chi,d\kappa\|_p\right),\\
 D_0(u,v)&=1+\|z\|_\infty^2+\|d\ell\|_\infty
                    +\|\nabla z,\rho,\sigma\|_p ,\\
 F(u)&=\sup_{a\le v\le b} D_0(u,v)^2/H(v).
 \end{split}
\]
Use sums for norms of tuples. Let $H\ge1$ be measurable and suppose the following number is bounded:
\[
 \int_a^b H(v)\,dv+\int_0^{U/2}F(u)\,du
       +\int_0^{U/2}\int_a^b H(v)^{-1}\|dT\|_2^2\,dv\,du.      \tag{31.3}
\]
The constants in the theorem may depend on that bound, the preceding geometric constants, $p,U,a,b$.

On each sphere solve the conformal Killing equation
\[
 \mathcal D_g P=A,\qquad
 (\mathcal D_g P)_{ij}=\nabla_i P_j+\nabla_j P_i
                                -(\operatorname{div}_g P)g_{ij}. \tag{31.4}
\]
Choose $P$ orthogonal to $\ker\mathcal D_g$ in $L^2(\Omega^2 d\mu_g)$. This weighting is important. Then
\[
 \sup_{0\le u\le U/4}\int_a^b\int |W|^2\,dv
      +\int_0^{U/4}\int_a^b H(v)\int |P|^2\,dv\,du \le C.       \tag{31.5}
\]
The incoming Weyl component appears in this estimate with precisely one negative angular derivative.

The following slightly weaker statement also holds if the terminal condition $A=0$ is replaced by a bounded $\int_0^{U/2}\|P(u,b)\|_2^2 du$. The proof includes this boundary contribution in the source. In particular smallness of that boundary term is not needed.

## Elliptic preparation

The adjoint of $\mathcal D_g$ on trace-free tensors is $-2\operatorname{div}_g$. Its principal symbol and that of $\mathcal D_g$ are isomorphisms at every nonzero angular covector in dimension two. Estimate (31.2) gives a closed range and trivial kernel for the adjoint from $H^1$ to $L^2$. Consequently $\mathcal D_g$ maps $L^2$ onto trace-free $H^{-1}$, and
\[
 \inf_{Y\in\ker\mathcal D_g}\|V-Y\|_2
          \le C\|\mathcal D_g V\|_{H^{-1}}.                     \tag{31.6}
\]
For instance, test $V$ against unit vectors orthogonal to the kernel, representing them by $\mathcal D_g^*\Psi$ with $\|\Psi\|_{H^1}\le C$. The same inequality holds for the weighted orthogonal projection with a constant depending on the lapse bounds. The sections $P$ in (31.4) depend smoothly on smooth input spheres since $\mathcal D_g\Omega^{-2}\mathcal D_g^*$ is an invertible elliptic operator on trace-free tensors. More explicitly $P=\Omega^{-2}\mathcal D_g^*(\mathcal D_g\Omega^{-2}\mathcal D_g^*)^{-1}A$. The inverses are smooth locally by the inverse rule in a fixed smooth tensor identification and elliptic regularity. No derivative of a projection onto the kernel is needed in the energy calculation.

## Incoming Bianchi equation at negative angular order

Use the exact generator-normalized Bianchi and Codazzi equations of Cz §2 in this convention:
\[
 \begin{split}
 (D A)^{\rm tf}&=(\theta/2-2\kappa)A-\mathcal D_g B
       -5z\widehat\otimes B-3\rho W+3\sigma{}^*W,\\
 B&=\operatorname{div}_g W-\tfrac12 dT+W\cdot z-\tfrac12 Tz.
 \end{split}                                                     \tag{31.7}
\]
Differentiate (31.4) by $D$. By naturality, this gives
\[
 \mathcal D_g(DP+B)=\mathcal R,\qquad
 \mathcal R=(\theta/2-2\kappa)A-
       [\dot{\mathcal D}_{2\chi}P]^{\rm tf}
        -5z\widehat\otimes B-3\rho W+3\sigma{}^*W,              \tag{31.8}
\]
where $\dot{\mathcal D}_{2\chi}$ varies the metric while keeping the one-form fixed. In particular
\[
 [\dot{\mathcal D}_{2\chi}P]^{\rm tf}_{ij}
   =-2[(\nabla_i\chi_j{}^k+\nabla_j\chi_i{}^k-\nabla^k\chi_{ij})
                    P_k]^{\rm tf}-2X_{ij}\operatorname{div}P .
\]
For $p_0=\|P\|_2$, $w_0=\|W\|_2$, $t_0=\|T\|_2$, the resulting negative-order estimate is
\[
 \|\mathcal R\|_{H^{-1}}\le C H(v)p_0+
                         C D_0(u,v)(w_0+t_0).                 \tag{31.9}
\]
To see this, test against a trace-free $\Psi$ of unit $H^1$ norm. In the first term use $A=\mathcal D P$ and integrate by parts, costing $\|\chi,\kappa\|_\infty+\|\nabla\chi,d\kappa\|_p$ by the $L^{p_*}$ bound for $\Psi$. In the variation term integrate the derivative in $\operatorname{div}P$ onto $X$ and $\Psi$. In $z\widehat\otimes B$ use Codazzi, integrating the derivatives on both $W$ and $T$ onto $z,\Psi$. The other two curvature terms cost $\|\rho,\sigma\|_p\|W\|_2$. All these estimates are intrinsic. In particular there is no hidden angular derivative of $W$ in (31.9). By (31.6) and the chosen weighted orthogonality,
\[
 \left|\int \Omega^2\langle P,DP+B\rangle\right|
  \le C p_0\{H(v)p_0+D_0(u,v)(w_0+t_0)\}.                     \tag{31.10}
\]

## Energy cancellation and propagation

Set $e(u,v)=\int |W|^2$, $f(u,v)=2\int\Omega^2 |P|^2$. The incoming projected Riccati equation in an orthonormal screen frame is $\nabla_N W=-T W-A$. Including the area variation,
\[
 \partial_u e=\int\Omega^2(-T|W|^2-2 W:A).
\]
On the other hand the Lie derivative of a one-form's squared norm and the area variation give
\[
 \partial_v f=2\int\Omega^2
        \{\kappa |P|^2-2X(P,P)+2\langle P,DP\rangle\}.
\]
Substitute $DP=(DP+B)-B$ and use the exact weighted Codazzi integration
\[
 -4\int\Omega^2\langle P,B\rangle
 =\int\Omega^2\{2 W:A+4W(P,d\ell-z)+2\langle P,dT\rangle
                                  +2T\langle P,z\rangle\}.       \tag{31.11}
\]
The $2W:A$ terms cancel. Formula (31.11) uses the derivative of the lapse weight only once. Introducing the weight in $f$ and in the orthogonality in (31.4) has avoided any $N\ell$ coefficient in the energy identity.

On the half slab $T$ is uniformly bounded. In fact $T$ is nonincreasing in affine time, the initial upper bound is assumed and the remaining affine time at each point is at least $(U/2)\inf\Omega^2$. The lower bound follows from (30.2) and regularity. The areas are uniformly comparable to their initial areas since $\partial_u d\mu_g=\Omega^2 T\,d\mu_g$, so $t_0\le C$. We have in addition
\[
 \int_0^{U/2}\int_a^b e(u,v)\,dv\,du\le C                     \tag{31.12}
\]
by integrating incoming Raychaudhuri in the initial labels and using the lapse and density comparison.

Use (31.10), (31.11) and Young's inequality with weight $H(v)$, for example $D_0 p_0 w_0\le H(v)p_0^2+D_0^2 w_0^2/(4H(v))$. This gives the one-sided inequality
\[
 \partial_u e+\partial_v f\ \ge\
   -C_1 H(v)f-C_1(1+F(u))e
   -C_1 F(u)-C_1 H(v)^{-1}\|dT\|_2^2 .                        \tag{31.13}
\]
All terms on the last line except the two energies are integrable under (31.3).

Take $\omega(v)=\exp((C_1+1)\int_a^v H(s)ds)$ and $E(u)=\int_a^b\omega e\,dv$. The weight is positive and uniformly bounded. Integrating (31.13) in $v$ gives
\[
 E'(u)\ge \int_a^b \omega H f\,dv+\omega(a)f(u,a)
       -C_1(1+F(u))E(u)-Q(u),                                 \tag{31.14}
\]
with $Q\ge0$, $\int_0^{U/2}Q\le C$. The terminal flux $\omega(b)f(u,b)$ is included in $Q$ and vanishes for $A=0$ there. There exists $u_*\in[U/4,U/2]$ with $E(u_*)\le C$ by (31.12). Multiply (31.14) by $\exp(C_1\int_0^u(1+F(s))ds)$ and integrate **from** $u$ **to** $u_*$ for $0\le u\le U/4$. Both the bound for $E(u)$ and the weighted spacetime integral of $f$ in (31.5) follow, together with a bound on $\int_0^{U/4}f(u,a)du$. The signature of the terminal $v=b$ flux is decisive. Without such a boundary bound the same argument includes the uncontrolled incoming-curvature flux from that surface.

## Consequence for the high-frequency mass mechanism

On $u=0$ suppose $v=r$ is the luminosity coordinate of SP-029, $c(a)=q$, $\epsilon^2=\sup_x\int |h|_c^2\to0$ and $Z_a=o(1)$. If (31.2)–(31.3) and the other geometric hypotheses hold uniformly and $W(0,b)$ is bounded in $L^1$, then
\[
 Z+|\mathfrak m(b)-\mathfrak m(a)|\le
        C\{Z_a+\epsilon+\epsilon^2\|K_c(0)\|_1\}.
\]
Here $T(0)$ is uniformly bounded by the half-slab estimate. If $K_c=1$ on the cone, or more generally $\epsilon^2\|K_c(0)\|_1=o(1)$, no order-one mass increase can be accounted for by such a slab. A shorter-interval version dispenses with terminal $W$ control. Replacing $K_c$ by $\rho$ in this consequence is also valid.

**Limitation.** The coefficient hypotheses permit $|\nabla z|,|\sigma|,|dT|$ of order $N$ on layers of $u$-width $N^{-2}$ at fixed $H$, but they require uniform integrals in (31.3) and control of angular first derivatives of the outgoing shape and non-affinity. They are genuine restrictions. A horizon matching by itself does not imply them. This is a conditional obstruction to one continuation scheme, not a proof of absence of positive-slope perturbations with complete future null infinity.
