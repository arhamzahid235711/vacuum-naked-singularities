# An affine optical construction at fixed Schwarzschild mass

This note develops a second construction of the optical and torsion controls used in the bridge manuscript. It works in the vertex-affine coordinate and requires neither the earlier flat-cone phase controls nor a prior normalization of the asymptotic slope. The main idea is to steer the torsion by changing the intermediate area factor, then to realize the prescribed area history approximately by vacuum shear with small total variation. A local inverse makes the endpoint equalities exact. All statements refer to a designated characteristic end.

## GF-050. Conclusions and limitations

**Intrinsic theorem.** Start with a smooth, eventually round expanding outgoing cone at a finite cut, with smooth finite normal connection. Use its unaltered vertex-affine parameter $v$ and Lie-transported angular labels in which the terminal conformal metric is $q$, a fixed round metric. In these labels the physical area factor on the tail is $\alpha(x)v+\beta(x)$ with $\alpha>0$. For every sufficiently large fixed $R$ there is an extension beginning on this round portion, ending at a cut of area factor $R$ with zero expansion and zero torsion, and round conformal metric on the terminal collar. Its intrinsic endpoint map admits a smooth local right inverse near these final values in the hierarchy of $H^m$ angular regularity for the area factor and its derivative, $H^{m-1}$ for torsion, with $m\ge6$. These data are solutions of the affine vacuum null constraints on one hypersurface.

Relative to the original round conformal tail, the deformation can have arbitrarily small uniform norm and total variation in $C^j$ for any one fixed finite $j$ by using sufficiently large $m$. With $t=\log v$ and $S=\frac12c^{-1}\partial_v c$, one can also make
\[
 \|v\Delta S\|_{L^1_tC^j_x}
   +\|v\Delta S\|_{L^{2,q_*}_tC^j_x},
 \qquad
 [\Delta c]_{C^{0,\gamma}_tC^j_x}
 \tag{50.1}
\]
arbitrarily small for any $q_*>2$ and $\gamma<1$, including the weak endpoint $q_*=\infty$. As in GF-040–044, a diagonal sequence gives convergence for every such fixed exponent, and the logarithmically weakened Lipschitz moduli of (40.2) can be included. One can control any prescribed finite list of angular orders in the same way.

**Application under the geometric matching assumptions.** Use the incoming matching of NE, TJ and the realization and displaced-vertex argument of VC from the bridge manuscript. One obtains complete perturbed vertex cones with complete future null infinity in a Schwarzschild region of the **same** mass $M=R/2$ for all examples in the approximating sequence. For a fixed eventually round input of VC the threshold on $R$ can be fixed uniformly during smoothing under the label conditions detailed below. The convergence is in (50.1) with $j=0$, uniform conformal norm, and total variation of the conformal difference. No control of the pointwise unweighted shear at the concentrating layers is asserted in this fixed-mass conclusion. The $j>0$ assertion for the intrinsic construction should not be transferred through the finite-regularity vertex cap without checking the available orders there and the input regularity. The same calculations on the two-face problem without a cap allow the indicated finite angular orders.

**Diverging scale.** Alternatively, the reference optical construction is uniform as $R\to\infty$ for each smooth input. Choosing $R$ after the number of concentrating groups recovers small unweighted $\|\Delta S\|_\infty$ as well, and hence the proposed stronger topology of GF-040. The affine reference is the same in both constructions. The use of a large mass in the latter regime has a specific optical reason, given in GF-056 below.

**Status.** GF-051–054 give a direct constraint-level proof of the intrinsic theorem. GF-055 is conditional on the stated incoming matching and spacetime realization results. This note does not control ADM mass on a chosen spacelike slice, the entire past radiation history, or derivatives of arbitrary order in the affine direction. Priority is unverified. Literature comparisons appear at the end.

## GF-051. A stationary terminal radius in the original affine gauge

Put $\sigma=1/R$ and $r=v/R$. Scale the metric by $R^{-2}$ so the prescribed terminal sphere has unit radius. On the old tail
\[
 \phi=\alpha(x)r+\sigma\beta(x),\qquad p=\partial_r\phi=\alpha(x),
 \qquad c=q .
\]
The affine generator changes by a constant factor independent of angle. Write $Z=\phi^2z$, where $z=\underline\eta$ in the convention of the bridge manuscript. In physical units the exact torsion equation on the round tail gives
\[
 \partial_v Z_{\rm ph}
   =(\alpha v+\beta)\,d\alpha-\alpha\,d(\alpha v+\beta)
   =\beta\,d\alpha-\alpha\,d\beta .
\]
Hence at a fixed scaled start $r_0>0$, $Z_{\rm in}=\sigma^2 Z_{\rm ph}(Rr_0)$ extends smoothly to $\sigma=0$ with value zero. The construction below also admits any finite smooth prescribed $Z_{\rm in}$ without smallness at a fixed scale.

Choose positive constants $r_0<r_1<r_2<T$ with
$r_1\max\alpha<1<r_2\min\alpha$. Fix two disjoint small intervals about $r_1,r_2$ inside $(r_0,T)$, separated by a gap. In interval $i$ take a smooth nonnegative function $h_i$ which is a square of a smooth compact bump, even about its center, with
\[
 \int h_i=1,\qquad \int r h_i(r)\,dr=r_i.
\]
Take $h_1$ a positive constant on a smaller open interval. For small enough $\sigma\ge0$, set
\[
 d_1+d_2=\alpha,\qquad r_1d_1+r_2d_2=1-\sigma\beta .
 \tag{51.1}
\]
Both functions $d_i(x)$ are smooth with a strictly positive minimum, uniformly in $\sigma$. For $\sigma>0$ require also $Rr_0$ beyond the old terminal round cut. Define
\[
 I_i(r)=\int_{r_0}^r(r-s)h_i(s)\,ds,\qquad
 \phi_b(r,x)=\alpha r+\sigma\beta-\sum_{i=1}^2 d_i(x) I_i(r).
 \tag{51.2}
\]
Then $\phi_b''=-\sum_i d_i h_i\le0$. It has the required initial jet and is identically one beyond the second window. It is positive everywhere and $p_b=\phi_b'$ is nonnegative, equal to $d_2>0$ in the gap. On the constant plateau of $h_1$, $p_b$ is affine in $r$ with angular-dependent coefficients.

For a positive area path $\phi$ define the one-form
\[
 \mathcal P(\phi)=\int_{r_0}^T(\phi\,d\phi'-\phi'\,d\phi)\,dr
    =[\phi\,d\phi]_{r_0}^T-2\int_{r_0}^T\phi'\,d\phi\,dr .
 \tag{51.3}
\]
Here $d$ acts only in the angle. If one formally prescribes the nonnegative additional potential $H^2=-\phi''/\phi$ in Raychaudhuri while keeping $c=q$, the resulting torsion endpoint is $Z_{\rm in}+\mathcal P(\phi)$. This is an auxiliary system. It is not a vacuum solution before approximation.

## GF-052. Exact angular one-form control in the auxiliary system

**Identity.** Choose a nonzero smooth bump $b$ compact in the constant plateau of $h_1$. Let $u=b''$, $w=u'$, $C=\int (u')^2dr>0$, and $U,V$ be smooth angular scalars. Perturb the scalar radius by
\[
 \psi=\varepsilon(uU+wV).
\]
Then exactly
\[
 \mathcal P(\phi_b+\psi)-\mathcal P(\phi_b)
       =-2\varepsilon^2 C(U\,dV-V\,dU).
 \tag{52.1}
\]

**Proof.** The boundary term is unchanged. The two mixed integrals in (51.3) are
$\int p_b\,d\psi$ and $\int\psi'\,d\phi_b=-\int\psi\,dp_b$. Both vanish since $p_b$ and $dp_b$ are affine in $r$ on the support, while $u,w$ have vanishing moments against $1,r$. The quadratic term uses
$\int u'u=\int w'w=0$ and $\int u'w=-\int w'u=C$. This proves (52.1). Disjoint windows add without cross terms.

To realize any prescribed smooth one-form $G$, take $f_j=x_j|_{\mathbb S^2}$ for the three Euclidean ambient coordinates in a unit round realization, and $g_j=G(\nabla f_j)$, so $G=\sum_jg_jdf_j$. Write $a_{j,\pm}=(1\pm g_j)/2$. Then $a_{j,+}^2-a_{j,-}^2=g_j$. Use six disjoint windows, one for each $(j,\pm)$, and denote their constants by $C_{j,\pm}$. In such a window choose
\[
 U=a_{j,\pm}\cos(n_{j,\pm} f_j),\qquad
 V=a_{j,\pm}\sin(n_{j,\pm} f_j),\qquad
 n_{j,\pm}=\mp(2\varepsilon^2 C_{j,\pm})^{-1}.
\]
The identity $U\,dV-V\,dU=n_{j,\pm}a_{j,\pm}^2 df_j$ shows that the total change is exactly $G$. The scalar amplitudes are allowed to vanish or change sign. No angular frame is needed. All phases are real smooth functions on the entire sphere.

Take
\[
 G_\sigma=-Z_{\rm in}-\mathcal P(\phi_b).
 \tag{52.2}
\]
The resulting $\Phi$ has unchanged endpoint radii and slopes and $Z_{\rm in}+\mathcal P(\Phi)=0$. To preserve strict concavity in the six windows choose $\varepsilon>0$ small so the sum of the absolute radial second derivative perturbations is less than half the lower bound of $d_1h_1$ there. Only the zeroth angular norm of the amplitudes enters this choice, since the angular frequencies do not enter the radial derivatives. This works uniformly for $\sigma$ in the compact range of GF-051. The perturbed path remains nondecreasing and positive. It coincides with $\phi_b$ outside the six windows.

**Controls for a local inverse.** Denote by $\mathcal K$ the six-dimensional conformal Killing one-forms of $q$, including both exact and coexact degree-one modes, and by $Y_1,\ldots,Y_6$ an orthonormal basis. Use three groups of controls:
\[
 \xi=(k_1,k_2,\ell,\zeta)\in
 (H^m)^2\times\mathbb R^6\times
 (H^{m+1}(T^*\mathbb S^2)\cap\mathcal K^\perp).
\]

* Replace $d_i$ in (51.2) by $d_i+k_i$. Keep $G_\sigma$ of (52.2) evaluated at the original $d_i$. The same mixed-integral cancellations hold since the changed baseline derivative remains affine in each window.
* Replace $G_\sigma$ in the six scalar oscillations by $G_\sigma+\sum_{\ell'=1}^6\ell_{\ell'}Y_{\ell'}$. This does not change either radial endpoint quantity.
* Use an ordinary conformal profile in the reserved gap. Let $B_0$ be a nonnegative nonzero smooth bump there. Put
\[
 J(x)=\int \Phi\Phi' B_0\,dr>0,\qquad
 c_\zeta=q\exp\big(B_0(r)q^{-1}\mathcal D_q\zeta/J(x)\big).
 \tag{52.3}
\]
Use the *base* $\Phi$ to define $J$, without varying it with the controls. The integral has a strictly positive minimum by the positive slope on the gap.

Write $\Phi_{k,\ell}$ for the explicit scalar path with the first two changes. In the two intensity windows define
\[
 H_{k,\ell}=\sqrt{-\Phi_{k,\ell}''/\Phi_{k,\ell}},
 \tag{52.4}
\]
extended by zero off those windows. It is smooth in $r$ with values in $H^m$, and depends smoothly on $(k,\ell)$ near zero. On the plateau the radicand is uniformly positive by the strict choice of $\varepsilon$. Elsewhere on each window the square root factors into the smooth nonnegative bump chosen for $h_i$ times $\sqrt{(d_i+k_i)/\Phi_{k,\ell}}$. This avoids taking a square root across an arbitrary zero. The same smoothness and uniformity hold for every fixed number of parameter derivatives on a sufficiently small ball. The high angular frequencies in the explicit histories are fixed before the approximation.

The ideal endpoint map uses
\[
 \begin{aligned}
 \phi''&=-(H_{k,\ell}^2+e(c_\zeta))\phi,\qquad
   e(c)=\tfrac18\operatorname{tr}((c^{-1}c')^2),\\
 Z'&=-\tfrac12\operatorname{div}_{c_\zeta}(\phi^2 c_\zeta')
             +\phi\,dp-p\,d\phi,\qquad p=\phi' .
 \end{aligned}
 \tag{52.5}
\]
It sends zero to $(\phi,p,Z)(T)=(1,0,0)$. For $\zeta=0$ the exact solution for the radius is $\Phi_{k,\ell}$. At zero the optical derivative in $k$ is the invertible matrix
\[
 \begin{pmatrix}-(T-r_1)&-(T-r_2)\\-1&-1\end{pmatrix}.
\]
It vanishes in the other controls since $e(c_\zeta)$ starts quadratically and the scalar oscillations have zero endpoint jets. The torsion derivative in $\ell$ is $\sum_{\ell'}\dot\ell_{\ell'}Y_{\ell'}$. In the broad conformal control the derivative is
\[
 -\tfrac12\operatorname{div}_q
       \left(\int\Phi^2 B_0'\,dr\ \mathcal D_q\dot\zeta/J\right)
     =\operatorname{div}_q\mathcal D_q\dot\zeta .
\]
Here integration by parts cancels the angular factor pointwise *inside* the divergence. On $\mathcal K^\perp$ this is a bounded isomorphism $H^{m+1}\to H^{m-1}$ by the one-form spectrum on the round sphere. Thus, splitting $Z$ into its two orthogonal projections, the full derivative is block lower triangular with bounded inverse. The remaining lower block differentiates the scalar controls at most once angularly. In particular no inverse of the nonlinear map from a scalar phase to a rough arbitrary one-form is being assumed: the phase controls after the base construction are only six real parameters.


## GF-053. A vacuum realization with a differentiable endpoint approximation

Let $P_{N,K}$ be the compact trace-free seed of (41.1), formed using angular profiles $T_j$ with $\sum_j\operatorname{tr}(T_j^2)=1$ and disjoint normalized radial bumps. For convenience its properties on $0\le y\le1$ are
\[
 \begin{aligned}
 {}[P_{N,K},\partial_yP_{N,K}]&=0,\qquad
 e_{N,K}=\tfrac18\operatorname{tr}((\partial_yP_{N,K})^2),\\
 \int_0^1 e_{N,K}\,dy&=1,\qquad
 \int_0^1\|e_{N,K}\|_{H^m}\,dy\le C_m,\qquad
 \int_0^1\|\partial_yP_{N,K}\|_{H^m}\,dy\le C_m/\sqrt N.
 \end{aligned} \tag{53.1}
\]
Here $N$ counts geometrically decreasing widths $w_i=4^{-i}$ and $K$ the repetitions within each group. On a group the angular bounds for $P_{N,K}$ and its radial derivative are $C_m\sqrt{w_i/N}/K$ and $C_m/\sqrt{Nw_i}$. Two different uses of the symbol $N$, for repetition count here and incoming tensor in NE, are unrelated.

In each of the two intensity windows divide the fixed interval into cells $[a_\nu,a_\nu+\Delta_\nu]$ comparable in length, with maximal length $\Delta$. Write $H_\nu=H_{k,\ell}(a_\nu+\Delta_\nu/2,\cdot)$. On this cell take the conformal metric
\[
 c_\nu=q\exp\left(\Delta_\nu H_\nu(x)
        P_{N,K}\!\left((r-a_\nu)/\Delta_\nu,x\right)\right).
 \tag{53.2}
\]
Use the ordinary profile $c_\zeta$ in the reserved gap and $q$ elsewhere. At every internal endpoint there are open collars on both sides with constant conformal metric. For each finite mesh, $N,K$, all seed fields are smooth in $r$ with values in $H^m$. The exact vacuum energy on the cell is
\[
 E_{\Delta,N,K}=H_\nu^2 e_{N,K}((r-a_\nu)/\Delta_\nu,x) .
\]
This follows from commutation at fixed angle in (53.1). It is important that the coefficient of the exponential in (53.2) be $\Delta_\nu H_\nu$, not $\sqrt{\Delta_\nu}H_\nu$.

Let $\mathcal E=H_{k,\ell}^2+e(c_\zeta)$ and extend $E_{\Delta,N,K}$ to the full interval by the actual vacuum energy in the gap and zero elsewhere. On a sufficiently small fixed control ball, uniformly in $\sigma$ as above, one has
\[
 \begin{aligned}
 \int_{r_0}^T \|E_{\Delta,N,K}\|_{H^m}\,dr&\le C,\\
 \sup_{r_0\le r\le T}
 \left\|\int_{r_0}^r(E_{\Delta,N,K}-\mathcal E)\,ds\right\|_{H^m}
      &\le C\Delta .
 \end{aligned} \tag{53.3}
\]
The same estimates hold for the first Fréchet derivatives in controls, in operator norm. Indeed each completed cell contributes exactly $\Delta_\nu H_\nu^2$ to the integral of the vacuum energy. The difference from the intended smooth integral on that cell is $O(\Delta_\nu^2)$, uniformly in the control derivatives by smoothness in $r$. The possible incomplete cell is bounded by $C\Delta$ using the second estimate of (53.1). The contributions outside the cells agree. There is no estimate requiring pointwise boundedness of $E_{\Delta,N,K}$.

Let $\mathcal R_{\Delta,N,K}(\xi)=(\phi,p,Z)(T)$ denote the actual affine vacuum intrinsic endpoint and $\mathcal R_0(\xi)$ the auxiliary endpoint of (52.5). Then
\[
 \|\mathcal R_{\Delta,N,K}-\mathcal R_0\|_{C^1({\rm ball};
       H^m\times H^m\times H^{m-1})}
   \le C(\Delta+N^{-1/2}). \tag{53.4}
\]
In particular the estimate is uniform in the number $K$ of repetitions.

**Proof.** For the optical pair subtract the integral systems. Terms multiplying the difference of unknowns have uniformly integrable coefficients. The remaining forcing term is $\int (E_{\Delta,N,K}-\mathcal E)\phi_0$ where $\phi_0$ is the ideal controlled solution. Write the difference as the derivative of its primitive from (53.3), integrate by parts once and use the bounded $H^m$ norms of $\phi_0,\phi_0'$. The result is $O(\Delta)$ uniformly up to every intermediate cut. Gronwall gives the same bound on the optical difference. To differentiate in a control direction, the additional forcing terms are the derivative of the energy times the optical difference, and the differences of energy or its derivative times the bounded ideal solution or its variation. The former is controlled by the first bound in (53.3), the latter by the same primitive argument. This proves the optical estimate with its derivative. In particular the vacuum area factors stay positive.

The optical part $\int(\phi\,dp-p\,d\phi)$ of the torsion equation consequently differs by $O(\Delta)$ in $H^{m-1}$ together with its derivative. The conformal source on the gap has the same profile on both sides and depends smoothly on the area factor. On all cells combined the actual profile satisfies
\[
 \int_{\rm cells}\|c'\|_{H^m}\,dr
 \le C\sum_\nu\Delta_\nu/\sqrt N\le C'/\sqrt N
\]
by (53.1) and the exact derivative of the exponential. The same estimate holds for its control derivative, while $c,c^{-1}$ and their control derivatives have bounded $H^m$ norms. Hence the integral of $\operatorname{div}_c(\phi^2 c')$ on the cells, including its parameter derivative, is $O(N^{-1/2})$ in $H^{m-1}$. This proves (53.4).

## GF-054. Exact endpoint and size of the deformation

The inverse of $D\mathcal R_0(0)$ in GF-052 is bounded uniformly over the compact parameter interval $0\le\sigma\le\sigma_0$ at a fixed smooth input. The high angular derivatives of $H$ may make the bound large, but they are finite and independent of $\Delta,N,K$. Choose a control ball on which the derivative of the ideal map, composed with the inverse at zero, is within $1/4$ of the identity. The choice can be made uniformly in $\sigma$ by smooth dependence and compactness. By (53.4), if $\Delta$ is small enough and $N$ large enough, the same deviation for the vacuum map is at most $1/2$, and its value at zero is within $C(\Delta+N^{-1/2})$ of $(1,0,0)$. The contraction
\[
 \xi\longmapsto \xi-(D\mathcal R_0(0))^{-1}
     (\mathcal R_{\Delta,N,K}(\xi)-y)
\]
on this ball solves the endpoint equation for every $y$ in a sufficiently small open neighborhood of $(1,0,0)$. The solution at $(1,0,0)$ has norm $O(\Delta+N^{-1/2})$. The vacuum derivative remains invertible throughout. In particular this is a genuine smooth local inverse, not just a sequence of approximate endpoints.

At fixed parameters, smooth angular input and output give smooth controls by the rotation argument used in BR. Include the fixed angular coefficients, $G_\sigma$, $Y_i$, $J$, Cartesian functions, local tensor fields, starting and target fields as auxiliary smooth parameters. The implicit function theorem at the actual solution applies when they are varied slightly. A common rotation of all the fields rotates the solution by uniqueness, fixing the six real coefficients. The orbit map into the original Sobolev spaces is smooth. All iterated rotation derivatives of the controls are therefore in those spaces, proving smooth angular regularity. The many different cell profiles are finite in number for any actual construction.

Take $m>j+2$ for the following size estimates. On the intensity cells the conformal difference from $q$ is bounded in $C^j_x$ by $C_j\Delta/(K\sqrt N)$. Its integrated radial derivative in $C^j_x$ is $O(N^{-1/2})$. Put $t=\log v=\log R+\log r$. The derivative in log time is bounded by $C_j2^N/\sqrt N$, independent of $\Delta,K$, because the windows lie in a fixed positive compact $r$-range. For each group $i$, the union of its log supports over all the cells has length at most $Cw_i$, independently of the mesh. No angular alignment estimate is necessary: the cells and all group intervals are in the original affine parameter scaled by a single constant. Hence
\[
 \big\|vS\,\mathbf 1_{\rm cells}\big\|_{L^1_t C^j_x}
       \le C_j/\sqrt N,\qquad
 \big\|vS\,\mathbf 1_{\rm cells}\big\|_{L^{2,q_*}_t C^j_x}
       \le C_{j,q_*} N^{1/q_*-1/2}. \tag{54.1}
\]
These follow by applying the decreasing-rearrangement proof of (41.5) to heights $C_j/\sqrt{Nw_i}$. The log moduli of the conformal difference follow by (41.6)–(41.7) with the new amplitude and derivative bounds. In particular $K$ can be increased after all preceding choices without affecting the inverse. The gap profile is small in both uniform norm and log derivative since its controlling $\zeta$ is $O(\Delta+N^{-1/2})$. It satisfies the same smallness conclusions. The estimates persist for targets sufficiently close to $(1,0,0)$ by the inverse above.

This proves GF-050 at the intrinsic level. A useful distinction is that the correction of a finite $Z$ used large but fixed angular frequencies in a smooth scalar history, while the final high-frequency limit in (53.2) is purely in the affine variable. The differentiated endpoint problem loses exactly the usual one angular order in the torsion equation. There is no uncontrolled derivative of a fast angular phase in the inverse of the rough part of the torsion.


## GF-055. From the exact optical inverse to a fixed-mass end

**Assumptions.** Use HZ, the incoming damping argument in NE, the higher jet statements JT and TJ, and the local and global realization arguments of VC. The present construction supplies the intrinsic inverse from the first paragraph of NE with starting cut $r_0$ and exit $T$. There is no need to invoke OP or BR to obtain that inverse.

For clarity, at any fixed mesh and finite $N,K$ the incoming starting fields and all required transverse jets at $r_0$ are taken from a smooth realization. The forward hierarchy depends smoothly on the intrinsic controls, in the orders used by NE and JT. No bound uniform in $\Delta,N,K$ is required for these fields, nor for the width of the backside strip. Introduce the late affine coordinate $s=\lambda(r-T)$, $\lambda>0$. Use the late conformal controls of HZ and TJ on $[1,2]$ and a round seed on $[0,1]$. Solving the optics backwards from Schwarzschild produces $(b,p_0,Z_0)$ at $s=0$, and feed $(b,\lambda p_0,Z_0)$ into GF-054. The change of generator is a constant boost. It preserves $Z$ and contributes $\lambda,\lambda^2,\lambda^{2+j}$ respectively to the incoming second fundamental form, the incoming extreme curvature, and its higher derivatives of order $j$. At $\lambda=0$ the incoming map therefore starts with zero incoming jets at $s=0$ for every nearby early control. Its linearized late endpoint is the Schwarzschild inverse exactly as in NE and TJ. One obtains exact matching at arbitrarily small positive $\lambda$ by that argument. The resulting reference sheet is a genuine vacuum constraint solution with nonnegative expansion: $\phi$ is positive and concave and its final derivative is zero.

The initial affine tangent from the vertex is $(\lambda/R)\partial_s$ on the terminal horizon, with no angular dependence in the factor. A translation by the matching graph preserves that fact. This is the input needed in the escaping-ray argument for constant first-order radial displacement. The late variable satisfies $\partial_t s=s+\lambda T$, uniformly bounded on $[1,2]$ for small $\lambda$, so all late contributions to (50.1) and the stated conformal moduli can be made arbitrarily small. The long intermediate round interval contributes none.

The displacement and cap estimates in GF-044 now apply at each fixed construction. They require only $j=0$ and make the final cone complete without changing the Schwarzschild mass. In particular the outgoing reference sheet itself is not the escaping initial data. A late Schwarzschild cut has radius $R$ in physical units, and the ambient exterior has mass $R/2$. Its complete future null infinity is the designated end in VC.

Here are the parameter choices for a given fixed eventually round input of VC. Keep a common bound on the last affine parameter at which the initial smoothing differs from the given terminal conformal class. Use the given smooth terminal relabeling or approximate its finite-regularity diffeomorphism in $C^1$ as in VC. Its determinant factors are uniformly positive and bounded, and the affine slopes of the smoothed inputs in those labels are bounded above and below by common positive constants. Their intercepts are uniformly bounded by convergence on the common terminal cut. Thus one can choose the same $r_i,T$ with strict margins in (51.1) for every sufficiently good approximation, and a common lower bound on $R$ ensuring $Rr_0$ lies on the old tail. Fix one such $R$ permanently. Derivative bounds of the incoming fields or of the terminal relabelings in high orders need not be uniform across the smoothing sequence. For each approximation build the finite-frequency scalar history (GF-052), then take $\Delta$ small and $N$ large enough for the inverse and all desired estimates, followed by $K$ for the modulus, $\lambda$ for incoming matching and $\tau$ for the vertex displacement. This diagonal sequence converges with the claimed norms and one fixed Schwarzschild mass. If the original terminal conformal metric merely converges at infinity with no common terminal cut, the separate truncation argument of GF-R3.7 need not supply such a fixed $R$.

For the alternative diverging-scale result, the prescribed initial $\sigma$-family at each fixed smoothing has the uniform bounds in GF-051–054. Choose $\Delta,N,K$ before making $R$ very large. The unweighted shear of the cells is bounded by $C_j 2^N/(R\sqrt N)$; the gap and late controls are also small with their derivatives. The region of change then leaves every compact affine interval. This gives the original smallness of VC in addition to (50.1) and the moduli. One may also impose convergence in $C^j_x$ on the smooth auxiliary profile for any fixed finite orders by the higher-$m$ choice already described.

**Total variation.** In either regime, in vertex labels at $j=0$ the conformal factors are uniformly bounded and $\int\|S\|_\infty\,dv<\infty$ for the reference input. From
\[
 \partial_v\Delta c=2\widetilde c\,\Delta S+2\Delta c\,S
\]
one gets $\operatorname{Var}_v(\Delta c;C^0_x)\to0$. Also $\int\|\Delta S\|_\infty\,dv=\|\Delta F\|_{L^1_t C^0_x}$. The unweighted Lorentz norms $L^{2,q_*}_vC^0_x$ of $\Delta S$ tend to zero in the fixed-mass construction as well. On the bounded pulse windows separated from the vertex this follows by comparability of $v$ and $1$ with constants depending on $R$. On the broad and late profiles it follows from their small log-time norms and their lower bounds on $v$. On a late interval with $v$ multiplied by a factor $A>1$, the conversion to unweighted shear multiplies its Lorentz norm by $O(A^{-1/2})$. The cap and escaping tail follow from the direct fixed-construction $L^1_v$ and $L^\infty_v$ estimates for the difference in GF-044.

## GF-056. Why the unweighted pointwise derivative bound distinguishes the two regimes

For affine data at a regular vertex let $\phi(0)=0,\phi'(0)=1$ in the vertex volume form. Suppose on every fixed compact affine interval the perturbed shear tends to the original one in $L^\infty_v C^0_x$ and that the original shear is continuous. Then the corresponding area factor and its derivative converge uniformly on those intervals by the optical ODE. The same conclusion follows from uniformly bounded shear and convergence of the integrated absolute difference. In particular an expanding cone with a positive terminal slope cannot be made to reach a zero-expansion cut on any fixed compact affine interval by such perturbations.

For the method here there is a further obstruction even if the matching interval is allowed to grow while the horizon radius stays fixed. On the exact horizon-reaching reference sheets, concavity and zero final expansion imply the area density never exceeds its final value. Integrated over the labels, every cut then has area at most $4\pi R^2$. The original expanding cone has a fixed finite cut with larger area. Local $C^1$ shear convergence, or uniform shear convergence with fixed corner values, makes this impossible. The displaced sheets may be chosen arbitrarily close to the reference on that same compact portion, so the obstruction persists along any such diagonal perturbation. More generally, if the exterior escapes by the same small displacement with uniformly bounded terminal angular distortion, the terminal horizon-reaching approximations cannot converge in the original strong pointwise derivative control at fixed $R$.

The $L^{2,2}_tC^0_x$ obstruction in GF-045 concerns the slope at infinity and applies independently of where the layer is placed. These are obstructions to this construction. They do not prove impossibility of fixed-mass instability in a stronger topology by a different spacetime mechanism.

## GF-057. Literature and independent checks

I searched arXiv by characteristic gluing, high-frequency vacuum limits, the Burnett conjectures, null dust, angular momentum and the relevant authors, and checked the following sources.

* Luk–Rodnianski, [arXiv:2009.08968v1](https://arxiv.org/abs/2009.08968), Section 9, especially Proposition 9.1, construct smooth vacuum approximations to characteristic null dust data. Their Theorem 4.7 concerns approximation in a spacetime region and has a support qualification discussed in Remark 4.9. Equation (9.1) gives the correspondence between additional potential $H^2$ here and their smooth density $f=2\Phi^2 H^2$ at unit lapse. The proof here does not apply their spacetime theorem. It uses a direct one-sheet estimate for a family with a differentiable endpoint map.
* Aretakis–Czimek–Rodnianski, [arXiv:2107.02449v1](https://arxiv.org/abs/2107.02449), study the linear and nonlinear gluing problem near Minkowski data, including its finite-dimensional obstruction space. Czimek–Rodnianski, [arXiv:2210.09663v1](https://arxiv.org/abs/2210.09663), exploit high-frequency perturbations to remove characteristic gluing obstructions. These works are important precedents for using quadratic effects in endpoint control.
* Czimek, [arXiv:2610.35836v1](https://arxiv.org/abs/2610.35836), Sections 2, 3, 6 and 8, supplies the affine hierarchy conventions and earlier angular-momentum and damping constructions. Section 6 uses a window in which the squared area factor is affine with a solved-for lapse, and rotating polarizations whose weighted symmetric memories cancel. The scalar identity (52.1) uses the optical part of the torsion in affine gauge.
* Chruściel–Cong–Gray, [arXiv:2407.03903v2](https://arxiv.org/abs/2407.03903), treat higher-order gluing in Bondi gauge near static vacuum backgrounds. Lee, [arXiv:2612.41294v1](https://arxiv.org/abs/2612.41294), posted December 24, treats an extremal Reissner–Nordström gluing threshold in a charged matter model.
* Huneau–Luk, [arXiv:2404.07659v1](https://arxiv.org/abs/2404.07659), review high-frequency limits. Huneau–Luk, [arXiv:2403.03470v1](https://arxiv.org/abs/2403.03470), study limits in generalized wave coordinates. Touati, [arXiv:2402.17530v2](https://arxiv.org/abs/2402.17530), constructs high-frequency vacuum metrics approximating null dusts in a spacetime setting. Huneau–Luk, [arXiv:2506.21779v1](https://arxiv.org/abs/2506.21779), construct approximations in a $U(1)$-symmetric setting.

I did not find the specific combination of (52.1), an affine vacuum approximation with the derivative estimate (53.4), and the fixed-mass complete-end application among those results. This is not a claim of priority. In particular the general idea of approximating an effective dust by gravitational radiation has substantial prior literature.


**Checks.** The script $\texttt{verify\_fixed\_scale.py}$ integrates the torsion identity (52.1) symbolically against an arbitrary quadratic baseline and its angular derivative, with a polynomial bump whose $C=40/1001$. It also checks the endpoint determinant. A numerical test uses a piecewise-constant analogue of the normalized cell energies and evolves the scalar optical system with its angular derivative, testing the first control derivative by complex-step differentiation. For 20 groups, increasing the number of cells from 8 to 512 lowered the maximum endpoint error from $9.25\cdot10^{-3}$ to $1.43\cdot10^{-4}$ and the maximum derivative error from $7.35\cdot10^{-3}$ to $1.16\cdot10^{-4}$. These are checks of the scalar calculation; the actual proof uses smooth compact profiles and analytic estimates.

## GF-058. Additional convergence in the free conformal data

The same scheme has several stronger convergence properties. Use the fixed physical mass version for the weak norms, or let $R$ diverge to include the unweighted uniform shear of VC. Assume the uniform terminal-label $C^1$ bounds in GF-055 and use $F=vS$ and $t=\log v$ throughout.

**Arbitrary subquadratic Orlicz growth.** For every finite Young function $\Psi:[0,\infty)\to[0,\infty)$ satisfying $\Psi(y)=o(y^2)$ as $y\to\infty$, one can obtain on the same sequence
\[
 \|\Delta F\|_{L^\Psi_t C^0_x}
      +\|\partial_t\Delta c\|_{L^\Psi_t C^0_x}\longrightarrow 0 .
 \tag{58.1}
\]
These are Luxemburg norms of the pointwise angular suprema. This includes arbitrarily slow prescribed losses of the critical quadratic growth.

Indeed the cell estimates bound both quantities uniformly in $L^2_t C^0_x$. To see uniformity even during smoothing, note that the zeroth angular size of the intensity $H$ is bounded by a constant from the upper bound on $d_i$, the positive lower bound on $\Phi$, and the strict curvature margin in choosing $\varepsilon$, independently of the angular derivatives of $G_\sigma$. If the amplitudes in (52.2) grow, take $\varepsilon$ smaller to retain the same margin. The fixed angular seed and all terminal-label conjugations have bounded zeroth-order norms. The coefficients of the gap profile and the late shear can be made small, and the displacement step can be made small in $L^1_tC^0_x\cap L^\infty_tC^0_x$. Formula (54.1) at $q_*=2$ gives the uniform bound for the cells. The original $F$ is in $L^2_t C^0_x$ by its affine regularity at the tip and eventual vanishing. The bound for $\partial_t\Delta c$ follows by the product rule. Both differences tend to zero in $L^1_t C^0_x$. For a scalar angular supremum $f$ of either difference and fixed $\lambda>0$, split at a sufficiently large fixed threshold to get
\[
 \int\Psi(f/\lambda)\,dt
   \le C_{\epsilon,\lambda}\|f\|_1+\epsilon\,\lambda^{-2}\|f\|_2^2 .
\]
The right side has arbitrarily small limsup. This proves convergence for every fixed $\lambda$ and hence (58.1). No selection depending on $\Psi$ is needed.

**A scale-critical Besov estimate.** For $2<q_*\le\infty$, the same sequence can satisfy
\[
 \sup_x\|\Delta F(\cdot,x)\|_{\dot B^0_{2,q_*}(\mathbb R_t)}
  +\sup_x\|\Delta c(\cdot,x)\|_{\dot B^1_{2,q_*}(\mathbb R_t)}
    \longrightarrow0 . \tag{58.2}
\]
In the seminorm on $\dot B^1$ constants at infinity are allowed. On the smooth controlled reference tail the order of the angular supremum and the dyadic norm can be strengthened to $\dot B^0_{2,q_*}(\mathbb R_t;C^j_x)$ and $\dot B^1_{2,q_*}(\mathbb R_t;C^j_x)$ for each fixed tolerated angular order. The displayed weaker order for the whole vertex construction avoids additional regularity assumptions in the initial smoothing.

To prove the cell estimate let $X=C^j_x$ in fixed smooth labels and keep all cell lengths comparable to $\Delta$. Separate the contributions of group $i$ across all the cells, extended by zero. Let $G_i$ denote either its mixed log shear or $\partial_t c$ there. Each is the derivative of a compact function $U_i$. For the mixed shear, $U_i$ is half the corresponding trace-free logarithm by commutation, and for the metric derivative use $c-q$ on this group. Constants $C_j$ below may depend on fixed smooth input. With $\Lambda_i=K/(\Delta w_i)$ the bounds are
\[
 \|G_i\|_{L^2_tX}\le C_j N^{-1/2},\qquad
 \|U_i\|_{L^2_tX}\le C_j N^{-1/2}\Lambda_i^{-1},\qquad
 \|\partial_t G_i\|_{L^2_tX}\le C_j N^{-1/2}\Lambda_i .
\]
They follow from the group amplitudes, a total support length $O(w_i)$ and one additional radial derivative costing $O(K/(\Delta w_i))$. For $\partial_t^2c$ the square of the log derivative obeys the same upper bound since its ratio to that derivative cost is at most $C\Delta\sqrt{w_i/N}/K$.

For a smooth dyadic annular projection $P_k$ at frequency $2^k$, the $L^1$ kernel estimates, applying one derivative to the kernel or one inverse derivative on its annulus, give
\[
 \|P_kG_i\|_{L^2_tX}
  \le C_j N^{-1/2}
         \min(2^k/\Lambda_i,\,\Lambda_i/2^k).
\]
No vector-valued Plancherel theorem is needed. Since $\log_2\Lambda_i=\log_2(K/\Delta)+2i$, summing first over $i$ then taking $\ell^{q_*}_k$ costs at most $C_j N^{1/q_*-1/2}$ by convolution with a summable sequence. The standard annular inverse derivative gives the metric estimate. The broad profile and the late one have bounded log support length and small fixed-order derivatives, giving small contributions by the same kernel estimates. The fixed smooth terminal relabeling is independent of $t$.

For the remaining approximation, displacement and escaping-tail errors, smallness in $L^2_tC^0_x$ of both differentiated quantities follows from their $L^1_t$ and $L^\infty_t$ estimates. Scalar Plancherel in $t$ at each fixed angle and $\ell^2\subset\ell^{q_*}$ suffice for (58.2). Thus no vector-valued square-function estimate for $C^0_x$ has been assumed. At $q_*=2$ the mixed-shear term would imply uniform $L^2_t$ convergence along individual generators. The generatorwise optical argument of GF-045 rules that out for the slope-collapsing sequence.

**More general continuity moduli.** For any preassigned countable family of increasing moduli $\omega_n(h)$ with $\omega_n(h)/h\to\infty$ as $h\downarrow0$, the corresponding uniform log-time seminorms of $\Delta c$ on $0<h\le1$ can be made small along a diagonal subsequence. In (41.6), first fix the derivative bound $B$ and then use the ratio assumption for all sufficiently short differences. The remaining differences are controlled by the amplitude $A\to0$ as $K\to\infty$. This permits a preassigned family, with no claim of simultaneous convergence for arbitrary sequence-dependent moduli.

