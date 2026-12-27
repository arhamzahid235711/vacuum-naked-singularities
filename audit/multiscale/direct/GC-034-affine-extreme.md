# GC-034. Intrinsic roughness on the retained outgoing cone

**Result.** At every sufficiently small fixed positive amplitude in either GC-027 family, the marked metric \(D_0\) fails to be twice differentiable along an actual generator at its front and its second affine derivative fails to be square integrable on every collar containing the full cut. Thus \(D_0\ne D_a\) for every smooth repair. This also holds in the supplied axial case under GC-017a–d, including its actual corrected terminal-zero profile, with no equatorial reflection or mode-one assumption needed. It need not follow from a bare existential witness with unspecified free auxiliary data.

Use GC-010 (3), (5), (11), (25), GC-017 (4)–(7), (13)–(15), (21) and the clock of GC-028d. Work at \(r=r_*=a_0^2\), \(\lambda=v/r_*\downarrow0\) on the old positive side of the front, before any late free choice. In the metric dilated by \(r_*^{-2}\), the affine generator is \(K=r_*\Omega^{-2}\partial_v\), and an orthonormal screen is \(r_*\) times the old one. Hence the GC-010 fields \(X\) and \(A=r_*^2\Omega^{-2}\alpha\) are exactly the affine shape and affine extreme in the dilated units. In particular
\[
 w=\Lambda-\Lambda_H=\int_0^\lambda m(z)\,dz,\qquad
 m=\lambda^{-2\kappa}(1+o(1)),\qquad
 A=-\lambda^{-1+2\kappa}\,S_s F_*+O_\epsilon(\lambda^{-.56}),
 \qquad s=\log(a_0/\lambda).
\]
Here \(m=\Omega^2\), \(F_*\) is the frozen forcing, and \(S_s=\exp(s\mathcal A)\) is the tensor transport of GC-017c. Indeed \(\lambda\partial_\lambda H_*=S_sF_*\) by the terminal zero, and \(A_*=-\lambda^{2\kappa}\partial_\lambda H_*\) in the fixed screen with \(W_0=1\). The remainder holds pointwise by angular embedding. The asserted affine normalization is unchanged by any fixed angular relabeling. On this cone \(w\sim\lambda^{1-2\kappa}/(1-2\kappa)\).

## Equilibrium check

Write \(B=f(\theta)\partial_\theta+h(\theta)\partial_\phi\) in the chart of GC-017b. Its middle meridional equilibrium satisfies \(f(\theta_e)=0\), \(\theta_e=\pi/2+O_\gamma(\epsilon)\), exactly the equator in the symmetric conformal chart. Put \(I_a=\int_0^\pi a^2\sin\theta\,d\theta\), \(D=\operatorname{div}_{g_0}B\). Then
\[
 d_e=2\kappa-D(\theta_e)/2
       =\epsilon^2(I_a-1)/4+O_\gamma(\epsilon^3)>0 .
\]
On the central band \((S_q B_*)_{\theta\phi}=\sin\theta\) and \(\operatorname{div}_q S_q B_*=2\cos\theta\,d\phi\). By (7), \(\eta_0=\epsilon\cos\theta\,d\phi/2+O_\gamma(\epsilon^2)\) with a spare derivative. Therefore
\[
 (F_*)_{\theta\phi}
   =\epsilon(-\sin\theta/2-\cot\theta\cos\theta-\sin\theta/2)
        +O_\gamma(\epsilon^2)
   =-\epsilon/\sin\theta+O_\gamma(\epsilon^2).
\]
The unknown axial rotation drops out of the leading deformation. Even if \(h(\theta_e)\ne0\), the entire orbit has this same forcing norm by axial invariance. By (13), \(S_s\) transports by an isometry with scalar factor \(e^{-d_e s}\) on this orbit. Hence
\[
 |A|(\theta_e)\sim a_0^{-d_e}|F_*(\theta_e)|
               \lambda^{-1+2\kappa+d_e}\longrightarrow\infty .
\]
The residual is smaller by a positive power. In affine distance the exponent is \(-1+d_e/(1-2\kappa)\).

For the stationary shear, subtract \(h(\theta_e)\partial_\phi\) from \(B\) when applying \(\mathcal A\) to invariant tensors. This is exact since the subtracted rotation is Killing for \(g_0\). The remaining field vanishes there. Its derivative in the oriented orthonormal basis obtained by first normalizing the azimuthal vector as the second basis vector sends the first basis vector to \(\epsilon\) times the second up to \(O_\gamma(\epsilon^2)\), with second column \(O_\gamma(\epsilon^2)\), using \(h'\sin\theta=\epsilon+O_\gamma(\epsilon^2)\). In this basis the skew action on trace-free symmetric tensors therefore has frequency \(|\nu_e|=\epsilon+O_\gamma(\epsilon^2)\), twice the skew frequency on vectors. The stationary tensor is invariant by uniqueness, so its equation there is a scalar \(-d_e\) times the identity plus this skew action. Thus
\[
 |H_0(\theta_e)|=\frac{|F_*(\theta_e)|}{(d_e^2+\nu_e^2)^{1/2}}
              =\sqrt 2+O_\gamma(\epsilon).
\]
This size is allowed. The estimates at the top orders in UE-016 and MS-7 use transverse shear with an integrable norm or a vanishing weight at the front. The fixed-amplitude Hölder order \(\epsilon^2/32\) in (21) is strictly below \(d_e/(1-2\kappa)\).

In the parallel screen the estimate for \(T(X-X_*)\) in GC-017d integrates from the common trace to \(X-X_*=O_\epsilon(\lambda^{.40})\). Hence
\[
 |\widehat X(\theta_e)-H_0(\theta_e)|
       \sim(\lambda/a_0)^{d_e}|H_0(\theta_e)|.
\]
Its difference quotient at \(w=0\) is unbounded. This proves failure of a second derivative at the cut itself, stronger than unbounded curvature approaching the cut.

## Integral check and physical data

There is a shorter proof sufficient to distinguish all smooth approximants. With \(M=S_s F_*\), integration in \(g_0\) gives
\[
 \partial_s\|M\|_2^2=\int [B(|M|^2)+(D-4\kappa)|M|^2]\,dA_0
                     =-4\kappa\|M\|_2^2 .
\]
Nonvanishing follows from the equatorial computation or by pairing \(F_*\) against \(S=S_{g_0}B\). Integration by parts and (7) give
\[
 \int F_*:S\,dA_0
 =-2\int\eta_0\cdot\operatorname{div}S\,dA_0
   -\tfrac12\int|S|^2dA_0+O_\gamma(\epsilon^3)
 =-8\|\eta_0\|_2^2-\tfrac12\|S\|_2^2+O_\gamma(\epsilon^3)<0.
\]
Indeed \(\operatorname{div}S=4\eta_0+O_\gamma(\epsilon^2)\) and the twist has nonzero leading deformation. Consequently \(\|A_*\|_2=a_0^{-2\kappa}\|F_*\|_2\lambda^{-1+4\kappa}\), dominating the residual \(O_\epsilon(\lambda^{-.56})\). Integrating \(|A|^2\) over the positive collar against \(d\Lambda\,dA_0\) diverges like the integral of \(\lambda^{-2+6\kappa}\) at zero. The angle-dependent origin \(\Lambda_H\) causes no Jacobian loss since the change of variables is triangular. The marked angular measure and the physical cut area are uniformly equivalent to \(dA_0\) there.

To read both tests on the marked metric \(G(\Lambda,\xi)\) itself, take angular Jacobi vectors along \(K\) modulo the generator. Their matrix \(J\) in a parallel screen obeys \(J'=XJ\), \(G=J^\top J\), with primes denoting affine derivatives. It is uniformly invertible near the cut. The fixed-seed boundedness and continuity of \(X\) imply \(J-J_H=O_\epsilon(w)\), so the leading power in the difference quotient of \(G'=2J^\top XJ\) survives, including its trace-free part. On regular cuts, affine Sachs gives \(G''=2J^\top(X^2-A)J\). Thus \(G''\notin L^2\) across the collar. Equivalently the conformal shear endomorphism \(\tfrac12 c^{-1}c'\) is \(J^{-1}\widehat XJ\), with derivative \(J^{-1}(-C\widehat X-A)J\). Even the determinant-normalized free metric fails the smoothness test. These are intrinsic affine assertions compatible with the locally integrable second derivative and absence of impulse in GC-017d.

