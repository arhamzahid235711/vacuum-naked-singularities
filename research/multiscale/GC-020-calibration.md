# GC-020. Obtaining a literal RSR regular four-tuple from finitely many raw SR interiors

**Claim and scope.** There is a nonempty family of SR vacuum interiors to which GC-017 §§a–e, GC-018 and the same comparison argument apply, such that the very same past light cone \(H\) admits a marking and homothetic cuts giving an RSR regular four-tuple, including a *smooth* permissible divergence-free seed. The change of cuts is axisymmetric and \(O_\gamma(\epsilon^3)\) at any prescribed finite order. The angular reparametrization needed before it is \(O_\gamma(\epsilon)\). This answers the optional **intrinsic boundary normalization** question in GC-017 §f, without invoking SR §18. It does not assert the changed cuts on \(H\) are reached by the original light cones emanating from the regular axis, or that the chosen exterior is obtained by a particular free outgoing prescription on a changed cut. The physical cone in GC-017 §e is kept in the original axis gauge. The optional claim should be used with this distinction.

**Inputs.** Same arXiv sources and conventions as GC-017. Use SR Theorem 9.1 **and its construction** (including the vanishing \(\ell=1\) projected curl discussed below), Lemma 16.1, Theorem 16.1 and Proposition 17.1. We do not assume continuity or uniqueness of the SR map from seeds to interiors. We use no results on existence of a fixed point of a map defined using that construction. There are finitely many separate calls to the theorem, with successively lower but arbitrarily large finite orders. The new argument consists of a finite-order estimate with losses for two exact SR interiors, successive calibration to a prescribed *finite* accuracy, then an elementary geometric change of cuts. All bounds below allow constants depending on every fixed order and auxiliary parameter. The small parameter is chosen after these.

## GC-020a. Boundary conditions used here

For a metric \(k\) let \(S_k b=\mathcal L_bk-(\operatorname{div}_k b)k\). Use the round metric \(q\), its projections, and the definitions of GC-017. Write \(\mathcal T=\epsilon_{\rm SR}(T_{\rm low},T_{\rm high})\). We take all seeds axially invariant and invariant under the additional proper rotation
\[
                 J:(\theta,\phi)\longmapsto(\pi-\theta,-\phi).
\]
Thus both seeds have zero \(\ell=1\) part. With the common cutoff \(\ell_0\) put
\[
 {\cal C}(k,b)=
 \left(\Pi_{1\le\ell\le\ell_0}\operatorname{curl}_k b,\ 
       \Pi_{\ell>\ell_0}\operatorname{curl}_k\operatorname{div}_k S_k b\right).
\]
We use
\[
                      {\cal C}(g_0,B)=\mathcal T.                 \tag{1}
\]
Here \(g_0,B\) are the *raw* axis-marked traces at \(u=-1,\ v=0\).

The \(\ell=1\) provision in (1) is worth making explicit. The arXiv source of SR at 2972–78 prescribes \(1\le\ell\le\ell_0\). Theorem 9.1(3), 3309, by itself only states \(2\le\ell\le\ell_0\). For the solutions used in its proof the equation in Proposition 13.1 at 4412 does prescribe \(1\le\ell\le\ell_0\). See also 4479, 4487, 4490, where the separate variable \(\mathfrak t\) for \(\ell=1\) has zero endpoint for these seeds regardless of an omitted amplitude. This provision persists in Proposition 13.2 and in the system of Proposition 15.1 (5109–11). Theorem 9.1 uses these solutions at 5127. This is the external input used here. If only Theorem 9.1(3) apart from its construction is admitted, the vanishing projected curl in mode one is an additional input for GC-020. The original fixed raw family of GC-017 §§a–e does not need this provision. The proof here uses the axial symmetry conclusion of GC-017a, without assuming the additional discrete symmetry of the *solution*.

We take a finite number of \(N_1\)'s. At each stage \(N_1\) may be much larger than the \(N_1\) of the next. SR lines 565–77 allow a common sufficiently large \(\ell_0\), then sufficiently small fixed \(\check\delta,\check p\), then small \(\epsilon_{\rm SR}\) for bounded normalized seeds. As in GC-017 put \(\epsilon=d_\gamma\epsilon_{\rm SR}\), with a fixed \(d_\gamma>0\) chosen small. The rescaled inputs below will have norms at most \(C_\gamma\epsilon\), and all raw estimates are \(O_\gamma(\epsilon)\).

## GC-020b. A radial estimate with finite losses

This section uses \(r=1+v,\ x=-v=1-r\), \(0<r<1\), at **fixed** \(u=-1\). Thus \(r\) is not the homothety scale. Prime denotes \(\partial_r\), \(d\) the angular exterior derivative, and \(\Delta\) the nonpositive round Laplacian. Use
\[
 \begin{gathered}
 g=r^2 k,\quad k=q+h,\qquad b=b(r),\qquad
 l=\log\Omega,\quad m=e^{2l},\quad D=2\Omega\underline\omega=xl'-b l,\\
 C=\Omega^{-1}\operatorname{tr}\chi=2/r+s,\qquad
 H=\Omega^{-1}\widehat\chi=r^2 A\quad\text{in covariant coordinate indices},\\
 z=\zeta=-r^2m^{-1}k(b',\cdot)/4,\quad
 \eta=z+dl,\quad\bar\eta=-z+dl,\qquad
 d_k=\operatorname{div}_k b,\quad d_0=\operatorname{div}_q b .
 \end{gathered}                                                   \tag{2}
\]
For scalar functions \(b l\) denotes differentiation. We use the collection \(U=(l,D,b,s,A,h)\). For any fixed \(n\), \(O_n(w)\) means a bound by a constant times \(w(r)\) after all words of length at most \(n\) in \(Z=rx\partial_r\) and fixed smooth angular derivatives (use \(q\) and rotations, or finite charts). Let \(\|U\|_{n,a}\) be the least common constant in
\[
\begin{array}{c|c}
\text{quantity}&\text{weight}\\ \hline
 l&r^{1-a}x^{-a}\\
 D,b,s&r^{-a}\\
 D',b',s'&r^{-1-a}x^{-a}\\
 A&r^{-a}x^{-a}\\
 h&r^{1-a}\\
 h'&r^{-a}x^{-a}.
\end{array}                                                       \tag{3}
\]
The exponent \(a>0\) here has no connection to the polar cutoff of GC-017. We can require \(\|U\|_{n,a}\le C\epsilon\) at any fixed orders and small fixed \(a\). This follows from SR Lemma 16.1 (5145–64), with the conversion to ordinary conormal derivatives given in GC-011b near \(x=0\). At the other endpoint, the norms of angular vectors, covectors and two-tensors in the SR estimate include respectively one factor \(r\), \(r^{-1}\), \(r^{-2}\). Thus \(b=O_n(\epsilon r^{-a})\), \(z=O_n(\epsilon r^{1-a})\), \(h=O_n(\epsilon r^{1-a})\) there, and similarly for \(l,D,s,A\). Higher conormal derivatives of the last metric, shift and lapse follow from the equations for \(k',b',l'\) in (2), (6) below and the weighted derivatives of the connection in that lemma. For example \(r\Omega\chi\) as an endomorphism is bounded there with the same derivatives, so switching projected to coordinate derivatives is harmless. Start with smaller losses than those in (3). These arguments also give \(|l|\le C\epsilon(1+|\log x|)\) near \(x=0\), by characteristics of \(xl'-bl=D\). The trace \(D(1)\) is constant on the sphere by the construction used in GC-017a. No estimate of \(A(1)\) is imposed.

Here and below a difference \([F]\) means the difference of the same expression on two exact solutions, possibly constructed at different orders. Comparisons by rotations use a simultaneous pullback of all fields. In particular \(k\) and \(h\) transform tensorially. For each sufficiently large fixed \(n\) there are finite \(N(n)>n,\ L(n)>1\) so that, for sufficiently small fixed \(a>0\),
\[
 \|[U]\|_{n,L(n)a}
 \ \le\ C_{n,a}\left(\|[\mathcal T]\|_{H^{N(n)}(q)}
                            +\epsilon\|[U]\|_{N(n),a}\right).         \tag{4}
\]
Here the individual bounds just specified hold through \(N(n)\) with loss \(a\). Constants may depend on these individual bounds divided by \(\epsilon\). Only a finite number of successive applications is asserted. In particular (4) is not a contraction in a single function space.

### Derivation of the scalar equations

First the following identities hold:
\[
\begin{split}
 -x(d_0'+2d_0/r)-d_0&=4D+Q,\\
 d_0/r+d_0'/2&=2r^{-2}(r^2D)'+2r^{-2}\Delta l+R,\\
 xr^2 c''+(1+3x)r c'+(\Delta+2)c&=M,\qquad c=\operatorname{curl}_q b .
\end{split}                                                       \tag{5}
\]
All three remainders are at least quadratic. We record details for signs, coefficients and endpoint weights. With products of tensors in \(k\), write \(\delta_d=d_k-d_0=b\log(dA_k/dA_q)\). Then
\[
\begin{split}
 Q={}&x(\delta_d'+2\delta_d/r)+\delta_d
       +xm(A\cdot S_k b+b s)-|S_k b|^2/4-b d_k\\
    &\quad+x(mC-2/r)d_k-d_k^2/2-2D d_k,\\
 R={}&2(m^{-1}-1)D'+2sD
     +2(r^{-2}\operatorname{div}_k\eta-r^{-2}\Delta l+d_0'/4)
     +4r^{-2}\eta\cdot\bar\eta\\
    &\quad-\delta_d/r-sd_k/2-b s-A\cdot S_k b/2 .
\end{split}
\]
For the first equation use incoming Raychaudhuri with \(\mu=\Omega\operatorname{tr}\underline\chi=-2+d_k-xmC\). Its derivative \((\partial_u+b)\mu\) at \(u=-1\) is \(\mu-x\mu'+b\mu\), and the incoming trace-free form divided by \(r^2\) is \(S_k b/2-xmA\). Outgoing Raychaudhuri is \(C'=-m(C^2/2+|A|^2)\). Substitution gives the first equation. For the second use the lapse identity at SR lines 2658ff,
\[
 Cd_k/2+b C+A\cdot S_k b/2
     =2m^{-1}D'+2CD+2r^{-2}\operatorname{div}_k\eta
                           +4r^{-2}\eta\cdot\bar\eta .
\]
It follows by using the incoming transport of \(C\) and the outgoing transport of \(P=D/2\) to eliminate \(\rho\) and using the same self-similar shear and expansion formulas. In the parentheses of \(R\), \(z\) has linear part \(z_{\rm lin}=-r^2 q(b',\cdot)/4\), so its divergence cancels \(d_0'/4\).

For the last equation of (5) one has the simple *coordinate one-form* identity
\[
 2xz'+\mathcal L_b\bar\eta=
  \tfrac12(\operatorname{div}_k S_k b-d d_k)
                   +(-2+d_k)(z+dl)-2xmC z .
\]
Indeed add \(x\) times outgoing torsion transport for \(\eta\) to incoming transport for \(\bar\eta\), in each case multiplied by \(\Omega\). In coordinate indices the right side before Codazzi is
\(x\Xi^\sharp\bar\eta+Y^\sharp\eta+\Omega(\bar\beta-x\beta)\),
where \(\Xi=\Omega\chi,\ Y=\Omega\underline\chi=-g+\mathcal L_b g/2-x\Xi\) and these endomorphisms use \(g\). Codazzi gives
\[
 \Omega(\bar\beta-x\beta)=
 \tfrac12(\operatorname{div}_k S_k b-d d_k)
 -E\,dl+(\mu+xmC)dl/2+(\mu-xmC)z/2-(E-2xm A^\sharp)z ,
\]
with \(E=(S_k b)^\sharp/2\) in the metric \(k\). Combining the terms proves the identity. Thus set
\[
 \begin{split}
 E_z={}&\tfrac12\{(\operatorname{div}_k S_k-\operatorname{div}_q S_q)b
                                -d\delta_d\}
      +d_k(z+dl)-2x(mC-2/r)z-\mathcal L_b\bar\eta,\\
 M={}&-2\operatorname{curl}_q
 \left(E_z-2x(z-z_{\rm lin})'-(2+4x/r)(z-z_{\rm lin})\right).
 \end{split}
\]
Then the claimed equation follows by using \(\operatorname{curl}_q\operatorname{div}_q S_q b=(\Delta+2)c\).

For later recovery we also have
\[
\begin{split}
 s'+2s/r&=-4l/r^2+R_s,\\
 (r^2 A)'&=-x^{-1}\left\{(\nabla_q\widehat\otimes(z_{\rm lin}+dl))
                           -r S_q b/2+R_A\right\},\\
 h'&=2 A+(4l/r+s)q+R_h ,
\end{split}                                                       \tag{6}
\]
where, in the notation of GC-017 (11),
\[
\begin{split}
 R_s&=2(1-m+2l)/r^2-2(m-1)s/r-ms^2/2-m|A|^2,\\
 R_A&=\nabla_k\widehat\otimes\eta-\nabla_q\widehat\otimes(z_{\rm lin}+dl)
       +\eta\widehat\otimes_k\eta-r^2 C S_k b/4+r S_q b/2\\
     &\hspace{10mm}-xm r^2|A|^2 k-r^2\mathscr L_{k,b} A+2D r^2 A,\\
 R_h&=2(m-1)A+(mC-2/r)k-(4l/r+s)q .
\end{split}
\]
Here \(\mathscr L_{k,b}\) is the fixed first-order angular operator of GC-017 §c, including its algebraic terms. The first equation follows from outgoing Raychaudhuri, the second from the **coordinate** shear equation, and the last from \(k'=2m A+(mC-2/r)k\).

### Size of remainders and radial inversion

Set \(B_*=\epsilon\|[U]\|_{N,a}\) in this argument only. At any fixed smaller order \(j\), taking \(N\) sufficiently large, the following \(O_j\) bounds hold with a loss \(b_*=C_j a\), where \(C_j\) can be increased a finite number of times. To shorten the next displays put \(b_*=b_1\), keeping \(b\) for the shift.
\[
\begin{array}{c|c}
 \text{expression in differences}&\text{bound divided by }B_*\\ \hline
 [Q]&r^{-b_1}\\
 [Q']&r^{-1-b_1}x^{-b_1}\\
 [R],[R_s],[M]&r^{-b_1}x^{-b_1}\\
 [R_A]&r^{1-b_1}x^{-b_1}\\
 [R_h]&r^{1-b_1}x^{-b_1}\\
 [b l]&r^{1-b_1}x^{-b_1}.
\end{array}                                                       \tag{7}
\]
In the first line it suffices to obtain \(r^{-b_1}x^{-b_1}\) first and use the second line to integrate at \(x=0\). For justification, all estimates are by the product rule with at most finitely many losses \(a\), placing the difference on one factor. Inverses of \(k\) are bounded, and \(m^{\pm1}=O_j(x^{-C_j a})\) by the pointwise logarithmic bound and small \(\epsilon\). The increments \(m^{\pm1}-1\) have an additional \(O(\epsilon r^{1-a})\) factor up to the same type of loss, and \(1-m+2l\) has two such factors by Taylor's formula with integral remainder. The same estimates hold for differences with one small factor replaced by its difference bound. In particular \(z-z_{\rm lin}\) has two powers of \(r\) before small losses, and \(\delta_d\) has one. Hence \(x(z-z_{\rm lin})'\) costs just one power of \(r\). In \(R\) the canceled divergence terms have two powers of \(r\) before division by \(r^2\). In \(Q\), the terms without a factor \(x\) have derivatives controlled using the ordinary prime rows of (3). For the \(x\)-terms use conormal differentiation on \(x\partial_r\) of their factors, with the ordinary \(h'\) row for \(\delta_d'\). These checks give (7) also after conormal commutations. The same product rule at \(r=1\) gives
\[
 \|[c(1)]\|_{C^j}\le C\big(\|[\mathcal T]\|_{H^N}+B_*\big).       \tag{8}
\]
Indeed the errors on replacing \(k\) by \(q\) in (1) are products with at least one angular derivative or zeroth-order factor of \(h\) and a factor of \(b\) or its derivatives. Apply the inverse of \(\Delta+2\) on \(\ell>\ell_0\) and use that \(c\) has zero mean.

Set \(X=r^2D\). Eliminate \(d_0\) from (5):
\[
 \frac{r^2 d_0}{x}=-4(X'+X/x+\Delta l)-2r^2R-r^2Q/x ,
 \qquad
 X''+X'/x+\frac{\Delta X}{x r^2}
     =-\tfrac12(r^2R)'-\frac{(r^2Q)'}{4x}-\frac{\Delta(b l)}x .    \tag{9}
\]
The right side of the last equation in differences is \(O_j(B_*r^{1-b_1}x^{-1-b_1})\), allowing the indicated derivative losses. For the mean \(X_0\) use the first equation:
\[
 (X_0/x)'=-r^2 R_0/(2x)-r^2Q_0/(4x^2).
\]
Integrate from \(r=0\), where \(X_0=0\). The difference is \(O(B_* r^{3-b_1})\) near the axis. Near \(r=1\) integrate by parts using \((1/x)'=1/x^2\). This gives \([X_0]=-r^2[Q_0]/4+O(B_*x^{1-b_1})\) and \([X_0']=O(B_*x^{-b_1})\). The same bounds for the remainder and the derivative hold with conormal derivatives by the equations and (7).

For a nonconstant harmonic of eigenvalue \(-\lambda\), \(\lambda\ge2\), the scalar second-order operator in (9) applied to \(w=r^{2-b_1}x^{1-b_1}\) is bounded above by
\(-c_{b_1}(r^{-2}+x^{-2})w\), with \(b_1\) positive and sufficiently small. Indeed for \(w=r^a x^d\) the ratio of the result to \(w\) is
\[
  \frac{a(a-1)-\lambda/x}{r^2}
     +\frac{a(1-2d)}{rx}+\frac{d(d-2)}{x^2}.
\]
The harmonic of \([X]\) has zero endpoint values since \(D(1)\) is constant. Comparison at interior extrema thus bounds its absolute value by \(C_{b_1} B_* w\), with additional decay in the harmonic index available by using more angular derivatives of the sources. This comparison only needs continuity up to the endpoints. For \([c]\) subtract its value at \(1\), independent of \(r\), and divide its equation by \(xr^2\). The resulting forcing is bounded by \(C(B_*+\|[\mathcal T]\|_{H^N})r^{-2-b_1}x^{-1-b_1}\) including the \(\lambda\) cost from this subtracted value. The operator is now
\[
 \partial_r^2+(4/r+1/x)\partial_r-(\lambda-2)/(xr^2).
\]
Use \(w=r^{-b_1}x^{1-b_1}\). The ratio is
\[
 \frac{a(a+3)}{r^2}+\frac{a-2ad-4d}{rx}
       +\frac{d(d-2)}{x^2}-\frac{\lambda-2}{xr^2},
 \qquad a=-b_1,\ d=1-b_1,
\]
again bounded above by \(-c_{b_1}(r^{-2}+x^{-2})\) even for \(\ell=1\). At \(r=0\) take \(b_1>a_{\rm in}\), where \(a_{\rm in}\) is the input loss in (3), so the barrier dominates there. The difference after subtraction vanishes at \(r=1\). Neither scalar comparison uses an estimate at a singular endpoint for the second derivative.

For completeness, these bounds give the conormal estimates with no need for a Green kernel. Around an interior point take an interval of length comparable to \(rx\) with \(r,x\) comparable to their initial values. Rescale to a fixed interval. Coefficients of the first derivative and their derivatives are bounded, and the potential and its derivatives are \(O_j(1+\lambda)\). The mean value theorem bounds the first derivative at some point by a constant times the function supremum. Integrating its first-order equation then bounds it throughout the interval by the source bound plus \(O(1+\lambda)\) times the function bound. Differentiate the equation to get any fixed number of derivatives with finite polynomial losses in \(1+\lambda\). One ordinary derivative costs an additional \((rx)^{-1}\), paid for near \(r=1\) by the \(x^{1-b_1}\) factor of the barriers. At every desired output order one can sum these estimates absolutely using Sobolev embedding and sufficiently many additional angular derivatives of the inputs in (7)–(8), since the losses per harmonic are polynomial. Thus (3) for \([D],[D'],[c],[c']\) holds with \(a\) replaced by \(b_1\), constant \(C_{j,b_1}(B_*+\|[\mathcal T]\|_{H^N})\), and \(c\) in the \(b\) row.

Next integrate \( (r^2 d_0/x)'=-r^2(4D+Q)/x^2\) from \(0\). Near \(0\) this gives the stronger weight \(r^{1-b_1}\) for the difference, and at \(1\) integration by parts as for the mean gives \([d_0]=-[4D+Q]+O(B_*x^{1-b_1})\) with \([d_0']=O(B_*x^{-b_1})\). The round Hodge inverse on \(\mathbb S^2\) now gives the required \(b,b'\) rows. Recover \(l\) by integrating \(l'=(D+b l)/x\) from \(0\), where \(l=0\). This uses the last line of (7), so no unknown multiple of \(dl\) needs to be estimated at the output order. Integrating \((r^2s)'\), \((r^2A)'\) in (6) from zero gives the claimed estimates for their differences. For example the shear primitive has forcing bounded by a constant times \(r^{1-b_1}x^{-1-b_1}\), including the linear terms, giving \(r^{2-b_1}x^{-b_1}\). Integrate \(h'\) from \(0\), where \(h=0\), to finish. Each of these integrations gives the conormal bounds by differentiating the first-order equations and using the same right sides. This proves (4). All operations at output order \(n\) were finite differentiations, elliptic inverses, radial integrations or harmonic sums with finite polynomial losses. Choosing the input order first large enough for them, then \(a\) small enough that every enlarged loss stays below \(1/10\), is legitimate. For any fixed number of consecutive applications work backwards with the order requirements, then choose the initial loss so that even the last loss is small.


## GC-020c. Finite calibration of the axial component

First make a canonical choice of near-identity uniformization of \(g_0\). Write \(g_0=e^{2\psi}G^*q\) with \(G(\theta)=\exp^q_\theta X(\theta)\), \(X\) orthogonal to round rotations in \(L^2(q)\), and \(\Pi_{\ell=1}\psi=0\). The map to \(g_0\) is smooth from \(H^{s+1}\times H^s\) to \(H^s\) at each sufficiently large \(s\), since the exponential here is pointwise. Its derivative \(2\psi q+\mathcal L_X q\) at zero is an isomorphism on these subspaces. Indeed the trace-free part \(S_q X\) is onto with kernel the conformal Killing fields. This follows from \(\operatorname{div}_q S_q X=(\Delta_q+1)X^\flat\) and absence of divergence-free trace-free two-tensors on the round sphere (or the two families of tensor harmonics). After projecting out rotations, the remaining gradients in mode one supply exactly the trace in mode one. The elliptic inverse has the stated one-derivative gain on \(X\). The implicit function theorem gives the normalization with rotation equivariance and local Lipschitz estimates. Let \(F=G^{-1}\), \(F^*g_0=e^{2\varphi}q,\ \varphi=\psi\circ F\). Compositions, inversion, pullback and differences at any fixed lower \(C^j\) orders have the corresponding estimates with enough spare orders, by differentiating the defining formulas. In particular \(\Pi_{\ell=1}\varphi=O_\gamma(\epsilon^2)\) by comparison with \(\psi\). Axial invariance persists in these coordinates.

In the conformal chart write \(t=-\cos\theta\), \(J_0=\partial_\phi\). Fix \(M_0,M_1,N_0\) as in RSR, and set
\[
 h_{\rm des}(t)=\epsilon\beta(\theta(t))+\epsilon^{M_0+1}t,\qquad
 V_{\rm des}=h_{\rm des} J_0 .
\]
Here \(\beta\) is the smooth function in GC-017 §a. The small added slope is important at the poles. This vector is invariant under rotations about the axis and under \(J\). For a raw trace \(g_0\) define
\[
 \mathcal P(g_0)=\tfrac12(1+J^*)\,
             {\cal C}\bigl(g_0,G^* V_{\rm des}\bigr).             \tag{10}
\]
The support conditions on the projections are automatic and the first harmonic is zero because the scalar outputs are axial and \(J\)-invariant. For each desired fixed lower order \(j\) there is a finite \(k\) such that on a small \(C^k\) ball of raw metrics
\[
 \|\mathcal P(g_0)\|_{H^j}\le C_j\epsilon,\qquad
 \|\mathcal P(g_0)-\mathcal P(g_0')\|_{H^j}
                  \le C_j\epsilon\|g_0-g_0'\|_{C^k}.              \tag{11}
\]
Here \(g_0'\) denotes a second metric. The constants do not require any estimates on the SR solution operator.

Fix an arbitrary power \(P_*>1\) and output order \(j_*\). Starting with \(\mathcal T_1=\mathcal P(q)\), select a raw interior \(U_i\) with trace \(g_i\) and prescribe \(\mathcal T_{i+1}=\mathcal P(g_i)\). Use finitely many stages, say \(P_*+3\) for integer \(P_*\). To implement the choice of orders, work backwards. At a given stage require enough raw estimates for all applications of (4), (11) still needed. To produce its normalized input in \(H^{N_{1,i}-3}\) by (11), require sufficient \(C^k\) bounds for the preceding trace. All requirements at an earlier stage in this finite recursion are finite. Choose each \(N_{1,i}\) with \(N_{2,i}\) large compared to the required raw orders. Choose a common \(\ell_0\) and small losses as in §a. Choose \(d_\gamma\) small enough for all normalized inputs at once, using (11) on fixed balls. Finally decrease \(\epsilon_{\rm SR}\) to meet the finitely many thresholds and keep the raw outputs in these balls. If desired one may smooth the inputs preserving both symmetries and the spectral support to error \(O(\epsilon^{P_*+3})\) in all the finitely required norms by round spectral truncation. This adds that error to the following estimates.

By (4) and (11),
\[
 U_{i+1}-U_i=O(\epsilon^{i+1})                                      \tag{12}
\]
in the successively weaker norms needed through the final stage. To see the gain without a continuity assumption, first use the crude \(O(\epsilon)\) estimates for every adjacent difference. If all differences with index \(i\ge j\) have a bound \(O(\epsilon^j)\), then for \(i\ge j+1\) the input difference is \(O(\epsilon^{j+1})\) by (11) at the preceding pair. For the first gain use also \(g_1-q=O(\epsilon)\). Equation (4) improves the bound for the indicated pairs to \(O(\epsilon^{j+1})\). This proves (12) by a finite induction with losses. Moreover \(J^*U_i-U_i=O(\epsilon^{P_*+1})\) at the necessary lower orders by iterating (4) on that pair, whose input difference is zero. This uses only that a simultaneous rotation preserves the equations and (1).

For the last raw metric \(g_0\) and shift \(B\) the symmetrization in (10) can now be dropped up to the same accuracy, by equivariance of uniformization and (11) for the unsymmetrized map. By (1), (10), (12),
\[
             {\cal C}(g_0,B-G^* V_{\rm des})=O(\epsilon^{P_*}).
                                                                    \tag{13}
\]
In conformal coordinates let \(F^*B=p(t)\partial_t+H_b(t)\partial_\phi\). The meridional field makes no contribution to the two scalar operators before projection in (13). Its metric dual is a meridional one-form, and the divergence of its deformation tensor is also meridional by reflection \(\phi\mapsto-\phi\), so both curls vanish. Put \(W=(H_b-h_{\rm des})J_0\), a divergence-free field for \(q\). On this subspace
\[
 \|W\|_{H^s}\le C_s\left(\|\Pi_{1\le\ell\le\ell_0}\operatorname{curl}_q W\|_2+
       \|\Pi_{\ell>\ell_0}(\Delta+2)\operatorname{curl}_q W\|_{H^{s-3}}\right)
\]
by the round Hodge inverse. The two scalar outputs before projection in raw coordinates are the conformal operators applied to \(W\), composed with \(G\). Their differences from the round operators *before* composition are at most \(C_s\epsilon\|W\|_{H^s}\) in \(H^{s-3}\), by product estimates. For the first output the low projection after composition differs from that before by \(O(\epsilon)\|W\|_{H^s}\) in \(L^2\), by change of variables against finitely many harmonics. For the second output, decompose the composed result into its low and high parts. The high part is \(O(\epsilon^{P_*})\) by (13), even after composing back with \(F\) in \(H^{s-3}\). The low part has size \(O(\|W\|_{H^s})\) in any fixed norm since it is finite dimensional, so its high projection after composing back costs \(O(\epsilon)\|W\|_{H^s}\). Absorb both errors. Consequently
\[
                   \|H_b-h_{\rm des}\|_{C^{j_*}[-1,1]}
                             \le C\epsilon^{P_*} .                 \tag{14}
\]
For the scalar estimate at the poles, take \(s\) sufficiently large relative to \(j_*\). In round polar Cartesian coordinates the axial coefficient is an odd component on a diameter divided by its radial variable. This gives an even function with a loss of one derivative. A derivative in squared radius costs at most two more derivatives since \(f'(r)/r=\int_0^1 f''(\tau r)d\tau\) on even functions. The same reasoning applies to the meridional coefficient divided by \(1-t^2\). This explains the claimed finite losses.

## GC-020d. Exact smoothing by a change of homothetic cuts

At every required finite order the final solution has \(B=\epsilon B_*+O_\gamma(\epsilon^2)\) in the original coordinates, with \(B_*=\beta J_0\) as in GC-017. Indeed already \(\mathcal T_i-\mathcal P(q)=O_\gamma(\epsilon^2)\) at these orders, and (1) includes the first mode. Hence the GC-017 §§a–e arguments apply unchanged, including the equation for \(D_{\rm div}=\operatorname{div}_{g_0}B\) and the flow estimates. In the conformal chart also \(F^*B=\epsilon B_*+O_\gamma(\epsilon^2)\) since \(F\) is near the identity. In that chart \(\varphi=O_\gamma(\epsilon^2)\). Indeed (7) of GC-017 and \(C_0-2=O_\gamma(\epsilon^2)\) from SR Theorem 9.1 give \(K_0-1=O_\gamma(\epsilon^2)\): the leading torsion is \(\epsilon\operatorname{div}_q S_q B_*/4\), whose round divergence vanishes. Now use \(K=e^{-2\varphi}(1-\Delta\varphi)\), the preliminary \(O(\epsilon)\) estimate and the bound for mode one after uniformization.

By (5)–(6) of GC-017 in this chart,
\[
 p(t)=\frac{\epsilon^2}{2}
 \left(\int_{-1}^t a(\theta(y))^2\,dy-\frac{\mathcal A}{2}(1+t)\right)
                         + O_\gamma(\epsilon^3),
 \qquad \mathcal A=\int_{-1}^1 a(\theta(y))^2\,dy .
\]
Here \(a(\theta)\) again denotes the polar cutoff. In particular
\[
 p(t)=\epsilon^2(1-t^2)(t-t_e)w(t),\qquad
 |t_e|\le C_\gamma\epsilon,\quad w\ge c_\gamma>0 ,
\]
with \(w,1/w\) bounded to all the prescribed orders. This follows from the signs and simple zeros established in GC-017b, including at \(t=\pm1\), and division by simple zeros. The coordinate \(\sigma=\operatorname{arctanh}t\) has \(d\sigma=dt/(1-t^2)\).

Choose a large desired finite order \(j\) exceeding all the tuple orders with a reserve. We may use \(j_*\ge j+12\) and \(P_*=(2j+40)(M_0+2)+10\) in (14). Let \(h_*\) be \(h_{\rm des}\) plus the cubic Hermite correction making \(h_*(\pm1)=H_b(\pm1)\), \(h_*(t_e)=H_b(t_e)\), \(h_*'(t_e)=H_b'(t_e)\). Its coefficients are \(O_\gamma(\epsilon^{P_*})\) since the nodes remain separated. The smooth target satisfies \(h_*'\ge\epsilon^{M_0+1}/2\) by the added slope, and so does \(H_b\) for small data. Thus
\[
                  T(t)=h_*^{-1}(H_b(t))
\]
is an increasing diffeomorphism of \([-1,1]\) in the prescribed finite regularity, fixing the endpoints and \(t_e\), and \(T'(t_e)=1\). It is \(O_\gamma(\epsilon^8)\) close to the identity in \(C^{j+8}\). In fact derivatives of order \(m\ge1\) of \(h_*^{-1}\) are bounded by \(C_m\epsilon^{-(2m-1)(M_0+1)}\), by differentiation of the inverse, and one applies the composition difference estimate to \(H_b,h_*\) on their common range. Define \(f(0)=0\) and
\[
           f'(t)=\frac{1-(1-t^2)T'(t)/(1-T(t)^2)}{p(t)}.          \tag{15}
\]
The ratio in the numerator extends to both endpoints with value \(1\), by division of \(1\mp T\) by \(1\mp t\). It is \(1\) also at \(t_e\). Dividing the numerator by the three simple zeros, then by \(\epsilon^2 w\), proves that \(f=O_\gamma(\epsilon^6)\) in at least \(C^{j+2}\). No regularity of \(H_b\) beyond the chosen finite reserve is used.

Write \(R=-u\) for the original homothety scale on \(H\), so its degenerate induced metric in the conformal chart is
\[
 R^2 e^{2\varphi}\left\{
 (dt+p\,d\log R)^2/(1-t^2)+(1-t^2)(d\phi+H_b\,d\log R)^2\right\}.
\]
Make the change
\[
 R'=R e^{f(t)},\qquad t'=T(t),\qquad
 \phi'=\phi-\int_0^t H_b(y) f'(y)\,dy .
\]
These angular formulas extend at the poles by the positive regular ratio \((1-T^2)/(1-t^2)\). Direct substitution, using
\((1-t^2)T'/(1-T^2)=1-p f'\), gives exactly the same metric form in the primed coordinates, with
\[
 e^{2\varphi'}=e^{2\varphi-2f}\frac{1-t^2}{1-T^2},\qquad
 p'=p\frac{1-T^2}{1-t^2},\qquad H_b'=h_*(t').
\]
Primes here denote transformed quantities. In particular \(p'\partial_{t'}\) is the round gradient of a mean-zero potential of size \(O_\gamma(\epsilon^2)\), obtained by integrating \(p'/(1-t'^2)\). The axial component is exactly the smooth permissible seed: \(h_*J_0=\epsilon B_*+z_*\), with \(z_*\) smooth divergence-free and \(\|z_*\|_{H^{M_1}}\le\epsilon^{M_0}\) after decreasing \(\epsilon\). The rotational constant in the RSR definition may be taken zero.

The transformed boundary lapse factor is
\[
      (\Omega'_0)^2=\frac{e^{-(1+2\kappa)f}}{1-p f'}.
\]
For a direct intrinsic check, let \(L=\partial_u+B/R\) be the original generator in the conformal chart. The original nonaffinity is \(L\log R^{2\kappa}=-2\kappa/R\). The new generator normalized by \(u'=-R'\) is \(L'=L/(Lu')\), where \(Lu'=e^f(1-p f')\). Its nonaffinity is therefore \(L'\log((R')^{2\kappa}(\Omega'_0)^2)\). This determines the displayed factor with the inherited normalization. Incoming Raychaudhuri for this generator gives exactly the RSR constraint (arXiv 1510ff) by replacing \(2R\Omega\underline\omega=\kappa\) in GC-017 (3) by \(\kappa-B'\log\Omega'_0\). This calculation only uses a change of parametrization on the actual null hypersurface. We have \(\varphi'=O_\gamma(\epsilon^2)\), \(\log\Omega'_0=O_\gamma(\epsilon^3)\), and all three normalized scalar fields are axially invariant. Thus both Sobolev requirements, including the azimuthal derivative bounds, in RSR lines 1552ff hold for the chosen hierarchy. The original \(\kappa>0\) is unchanged.

This proves the claimed intrinsic regular four-tuple. No choice of global eikonal extension of \(u'\) or prescription of free data on a new angular section is involved. In particular the proof of existence and matching of the physical reference near the original light cone is the raw one from GC-017 and GC-018.

