# UE-017. The true starting cut and the late physical prescription

Agent 1, 27 December 2026. Targeted review of MS-7e and the changes at GC-024c–e, GC-028d, UE-006 §§2–3 and MS-5a0. I use the intrinsic cap of UE-014, its stationary estimate UE-016 and the gauge conventions of the research notes. This checks the new steps conditional on the preceding constructions. It also gives the version retaining the original incoming optical clock on the whole reference sheet. It does not infer radial regularity from the original angular estimates alone.

## 1. Fixed expansion and regular charts

**Starting cut.** In the model \(Q=|\mathbf Y|/Y^0\). The numbers used in (AR14)–(AR17) have the strict margins
\[
 .65<\frac{1-.19}{1+.19}\le\frac{1-s}{1+s}\le
     \frac{1-.14}{1+.14}=\frac{43}{57}<.76<
     \frac{.87}{2-.87}<.78
               \quad(.14\le s\le .19).
\]
The lower bound still holds at \(s=.20\). The first inequality on the right is important. The \(.75\) coverage emphasized after (H11) alone would be insufficient. The actual boundary radius there is \(.769911\ldots\), so the *same* lower Lipschitz and degree proof gives the closed ball of radius \(.76\), with a margin, for all sufficiently small preliminary size. The entire geodesic for \(0\le\ell\le .87\) stays strictly inside the curvature region in (S14), up to a fixed small error for the Cartesian-to-wave change. At \(v=1\) the affine and timelike coordinate scales through the regular interval are bounded above and below on the original shell. Other scales follow by homothety. The reverse family from \(p(\sigma)\) reaches \(v=6\sigma\) at model \(s=1/6\), \(Q=5/7\). Choosing \(|Z|\le11/2\) gives boundary radius \(11/15>5/7\) and \(11/15<.75\). A perturbed map covers a slightly smaller closed ball, for example radius \(.725\), which suffices. No requirement that its image include the model boundary sphere of radius \(11/15\) is justified or necessary. The affine graph launch lies in \(.14<s<.19\) with fixed room.

**Expansion test.** At either fixed point, (12) of GC-027 yields \(v=1\) on the unit edge and \(K=-N\) there. In the reversed affine chart \(N=\partial_u\) is parallel. The system at fixed \(u\) in (M2) has integrable Lipschitz coefficient in the other variables, so the solutions backwards into the positive band agree, with \(v=1,\ \omega\) constant and \(\lambda=\Lambda(\omega)-s\). This statement applies to the actual rays. It does not require regularity of the first affine derivative of their angular Jacobi fields at the edge.

At \(s=.14\), the wave-chart embedding \(P\) and parallel frame \(A\) through \(H^{k+1}\) come from
\[
 \partial_A P^\mu=({\sf E}^{-1})_A^i(e_i-c_iN)^\mu,\qquad
 \partial_A F_b^\mu=\Gamma(\partial_A)_b{}^d F_d^\mu
         -\Gamma^\mu_{\nu\ell}(P)\partial_A P^\nu F_b^\ell .
\]
Here \(F_b\) denotes any member of the parallel tetrad, and the second Christoffel symbol is in the smooth wave chart. Substitute the first equation into the second and use the \(M_k\) bounds by weak compactness on that cut. (AR2) gives \(P\) through \(H^{k+2}\). The quantitative part needs much less. The inverse regular exponential map applied to \(P\) gives the affine length and directions in the regular tetrad. In particular both the length and the angular map and inverse have bounded \(H^j\) norms for \(8\le j\le k-8\), uniformly before proving any rate. Angular composition at the regular endpoint costs no derivative beyond these bounds. The inverse uses the fixed lower differential and degree margin above.

**Jacobi integral.** The skew part of \(\nabla F\) vanishes on the orbit since its two spatial vectors are invariant under the axial rotations and the proper half-turn. The proper-time normalization is needed here. Thus \(F(p)=-2T,\ \nabla_K F(p)=K\). For \(J=F\) or an angular Jacobi field at fixed affine length, write the Jacobi equation in a frame parallel from the vertex. Through the regular starting cut use (S13)–(S14) and the differentiated geodesic, frame and Jacobi equations on the indicated compact neighborhood. Their errors and first affine derivatives relative to the parallel flat expressions are \(O_\gamma(\epsilon)\) in \(H^j\), also at the varying endpoint. At that endpoint the two parallel tetrads have a change matrix bounded through \(H^j\) and this matrix is constant along each subsequent generator. In particular the parallel representation does not differentiate a singular transverse connection.

With \(\lambda_\ast=\Lambda-.14\) the remaining equation at fixed \(s\) reads
\[
 J(s)=J(\lambda_\ast)+(.14-s)J'(\lambda_\ast)
                    +\int_s^{.14}(z-s)\mathcal B(z)J(z)\,dz .
\]
Here the prime on the regular data is the affine derivative. The \(H^j\) algebra and \(\int_0^{.14}z\|\mathcal B\|_{H^j}\,dz
\le\|z^{1/3}\|_2\|z^{2/3}\mathcal B\|_{S_j}=O_\gamma(\epsilon)\) give absorption and convergence in \(H^j\) to the endpoint. At that endpoint the angular variation of the actual intersection adds \(K\,d\Lambda\), which disappears from all the screen inner products. The low variations from (M2) identify these limiting inner products with the actual cut metric. In the parallel frame
\[
 F=-2T_\parallel+\Lambda K+O_{H^j}(\epsilon),\qquad
 |B|_g^2=g_{(4)}(F,F)=-4+4\Lambda+O_{H^j}(\epsilon).
\]
The sign follows from \(g_{(4)}(T_\parallel,K)=-1\). This gives (AR16) and \(\Theta^*g-q=O_{H^{j-1}}(\epsilon)\). In particular the endpoint argument uses a value of \(J\), never an unweighted integral of the extreme \(W_0\).

At the regular cut the shape comes from the quotient Jacobi matrix and its derivative. From there to zero the parallel-screen shear equation and the trace bounds give
\[
 \|\widehat n(s)\|_{H^{j-1}}\le C_{j,\gamma}\epsilon
      \left(1+\Big(\int_s^{.14}z^{-4/3}dz\Big)^{1/2}\right).
\]
Its square is integrable with size \(O_\gamma(\epsilon^2)\). On the regular part \(J_{\rm screen}=\lambda I+O_\gamma(\epsilon\lambda^3)\) and \(J'_{\rm screen}=I+O_\gamma(\epsilon\lambda^2)\), including angular derivatives. The integrand in GC-027 (13) is consequently \(O_\gamma(\epsilon^2\lambda^4)\) near the vertex with no inverse-radius loss. Substitution \(\lambda=\lambda_\ast(\omega)t\) on this smooth part, and fixed \(s\) on the remaining part, give (AR17). The trace-free symmetric gradient composed with divergence on the round unit sphere is \(\Delta_q+1\) on one-forms in the conventions of MS-7e. Exact and coexact first harmonics have no invariant vector under this proper rotation group. Hence the stated inverse for the direction change and the analogous scalar inverse for \(\varphi\) have no residual axis mode. The preceding estimates recover the rates after the small norm is absorbed.

**Conormal and Fermi rates.** At \(i=j-3>12\), use (S19) with ordinary rotations. All appearances of \(G_{i-1}\) have small coefficient, and \(A_i=O_\gamma(\epsilon)\) from the just recovered rates and the front formulas. Thus \(G_i=O_\gamma(\epsilon)\). In (S8) the factor \(s^{2/3}\) on \(\partial_s W_h\), \(h\ge1\), absorbs \(\bar c_m\partial_s W_{h-1}\) by \(c=O(s)\), as well as \(C_{\bar m}W_0\) and the angular derivative on \(W_0\). In the second row at zero there is no \(s^{-1/6}\) coefficient multiplying \(W_0\). Indeed \(B_{\bar m}\) uses the regular trace. This yields the claimed \(s^{-1/6}\) pointwise power for \(h\ge1\). Dyadic Sobolev on the first component gives the \(s^{-7/6}\) power. Then \(sW_0\) and \(sW_3\) have powers \(-1/6\) and \(5/6\), respectively. These suffice for the successive conormal differentiations in MS-7e with its two angular orders per step. The fixed-cut bound for \(l_{Li}\) is preserved since \(5/6>3/4\).

The Fermi construction uses only compact spacelike segments within the slightly larger timelike subcone. One can take model targets of ratio at most \(.76\), with all model segments of that same or a smaller ratio and therefore strictly inside (S14). The actual segments remain there by preliminary smallness. In the parallel frame along a spatial radial segment, the temporal variation has initial data \(T,0\) since the centre is geodesic and the tetrad parallel. The spatial variations with Cartesian velocity as parameter have initial data \(0,E_i\). Jacobi estimates as above thus give the Fermi metric deviation \(O_\gamma(\epsilon)\) in all required regular orders. Euclidean lower differential and degree margins follow from the preliminary regular bounds, before using the rate. On the overlap read points as emitted rays at \(\Lambda-s\) in directions \(\Theta^{-1}(\omega)\). The recovered \(H^j\) rates, the ordinary geodesic equations and (G1) then give the \(O_\gamma(\epsilon)\) rates of the actual charts and frames at \(s=.14\). From that cut to \(s=.19\) one has ordinary geodesic and parallel transport on a fixed regular interval with model radius ratio decreasing. The charts agree by uniqueness. Homothety gives the estimates at other scales and for the scaled mixed derivatives. Thus no estimate beyond the valid endpoint of (S5) was used. I find no defect in MS-7e with these margins.


## 2. Exact raw clock and smooth approximations

Use \(t\) here for the original outgoing sheet parameter called \(v\) in GC-024d. Let \(r_\ast=a_0^2\), \(V_R=t/r_\ast\), \(\Lambda\) the marked affine parameter after that dilation, and \(s_{\rm old}=r_\ast\Lambda\). On a generator of the old physical sheet \(u_{\rm old}=-r_\ast\),
\[
 \Theta_t' = b^{\rm out}(t,\Theta_t),\qquad
 l(t,\xi)=\Omega_{\rm old}^2(t,\Theta_t)
             =\frac{ds_{\rm old}}{dt}
             =\frac{d\Lambda}{dV_R}.
\]
Here and below \(\Theta_t\) includes the fixed angular identification with the marked directions. The old nonaffinity for this generator is \(d\log l/dt\). These identities use the affine normalization of the vertex, including its constant dilation. One cannot choose a new angular boost to set an affine origin.

On the true late overlap write \(\Theta_t^*\gamma_{\rm old}=R^2 c,\ \det_q c=1\). Then the constraint is
\[
 R_{tt}-(\partial_t\log l)R_t+
           \tfrac18\operatorname{tr}((c^{-1}c_t)^2)R=0 .
\]
I checked the terminal choice GC-024d as follows. The finite logarithmic extension gives high mixed derivatives on a fixed compact interval. The map \(f\mapsto\Theta=\exp^q\nabla_q f,\ J=d(\Theta^*A_q)/dA_q,\ c_\Theta=J^{-1}\Theta^*q\) only uses the first two derivatives of \(f\) in the normalized metric and Jacobian. Thus the equation for \(J-A^2/\langle A^2\rangle\) is smooth from mean-zero \(H^{m+2}\) to mean-zero \(H^m\) in the stated neighborhood. The slope derivative in \(f\) vanishes at \(f=0\), since on the new varying interval \(l=1\) and the source is quadratic in \(c_t\), zero there for \(f=0\). The derivative of \(J\) is \(\Delta_q\). The implicit equation therefore fixes \(A=\alpha\sqrt J\), with \(A>0\) and constant \(\alpha>0\). Once the conformal shape is constant, \(R_t/l=A\). Integrating a unit-mass bump times \((r_\ast\sqrt J-B_1)/A\) in the lapse \(l\) changes the intercept \(B_1\) by \(r_\ast\sqrt J-B_1\) exactly. Consequently for \(t\ge2\),
\[
 R=\sqrt J\,(\alpha t+r_\ast),\qquad
 \Lambda=V_R+d(\xi),\quad
 \phi=R/r_\ast=A\Lambda+B,\qquad
 B=A(1/\alpha-d),\qquad c_\infty=J^{-1}\Theta_\infty^*q .
 \tag{L17.1}
\]
In particular \(\gamma_{\rm old}^{\rm out}=(\alpha t+r_\ast)^2 q\) in the final shifted angles. In the original marked angles the density and area slope are generally variable.

The quantities \(d-1,\ A-1,\ B,\ c_\infty-q\) have the required finite small ordinary norms. To see the constant of integration in \(d\), start at \(t_c=r_\ast\) on the regular crossing, where \(\Lambda(t_c,\cdot)=2+O(e)\) with the angular estimates of the genuine ray. This also follows by (AR16) and the affine integral in GC-011c. Continue from there by the regular compact ODE
\[
 d(\xi)-1=\Lambda(t_c,\xi)-2+
          r_\ast^{-1}\int_{t_c}^{2}(l(t,\xi)-1)\,dt .
\]
Thus the calculation never differentiates the singular power clock at the rough cut. Constants may include \(r_\ast^{-1}\) and the extension constants. Here \(e\) denotes the smallness of the combined low data entering the future argument, with all geometric parameters and finite orders fixed first. For the use of UE-006 it suffices to have the regular \(c\) through \(C^{87}\) and \(\phi\) through \(C^{86}\) as functions of \((\Lambda,\xi)\). The raw inverse clock \(V_R(\Lambda,\xi)\) is close to \(\Lambda-1\) through \(C^{86}\) on the same regular interval by \(l>1/2\), smooth inverse differentiation there and the displayed constant. One can fix \(L_b=3/r_\ast+4\), so the constant-shape unit-speed tail has already begun below \(L_b\). For any larger fixed choice the same proof applies. The original auxiliary spatial ball still only uses \(0<V_R\le48\) and its relative collar, since \(48a_0^2<a_0/2\). The later length does not change the earlier existence domain.

**Compatibility of the true optical label.** On the unperturbed spatial face the forward label \(v^+\) restricts to \(|\mathbf x|/2=V_R\). Both have the same future-increasing optical root there. Their normal derivatives agree by the null eikonal equation on the spacelike face. Their future normal null geodesics are the same in the shared regular collar. Thus \(v^+=V_R\) on that collar. The regular Cauchy and genuine ray convergence gives
\[
 v_j^{\rm near}(\Lambda,\xi)\longrightarrow V_R(\Lambda,\xi)
\]
through the needed mixed orders on \(2-4c_\ast\le\Lambda\le2+5c_\ast\), with \(c_\ast\) decreased in advance if needed. This checks equality of the overlap function on a whole interval, including its additive constant and differential.

**Splice in the true labels.** Use \(\lambda=\Lambda\) to label every data set by corresponding affine values. Let \(A_1=2+2c_\ast,\ A_2=2+3c_\ast,\ V_0=1+c_\ast\) and fix \(\chi\) equal to one near and below \(A_1\) and zero near and above \(A_2\). Smooth \(H=\log(q^{-1}c)\) and the scalar \(D=V_R(\Lambda,\xi)-\Lambda+1\) independently in \(C^{85}\) on the regular half-line starting at \(A_1\). Subtract a radial cutoff times the respective constant terminal field, mollify the compact remainders with the regular germ on the left and project the matrix onto symmetric trace-free endomorphisms. Restore the cutoff times a smooth approximation of each terminal field. The matrix tail may be chosen to be the logarithm of
\[
 c_{\infty,j}=J_j^{-1}\Theta_{\infty,j}^*q,\qquad
 J_j\,dA_q=\Theta_{\infty,j}^*dA_q
\]
by smoothing the displacement of \(\Theta_\infty\) in \(C^{86}\) and retaining the strict inverse margin. On \(H^{m+2}\) information as in GC-024d one can choose \(m\ge90\) for this use. All approximations \(H_j^\sharp,D_j^\sharp\) can be taken constant along each ray for \(\lambda\ge L_b+1\). Choose these approximations with uniformly small \(C^{85}\) norms, for a fixed seed and all sufficiently late indices. On the transition use
\[
 \begin{split}
 c_j&=q\exp\{\chi\log(q^{-1}c_j^{\rm true})+(1-\chi)H_j^\sharp\},\\
 V_j&=\chi v_j^{\rm near}+(1-\chi)(\lambda-1+D_j^\sharp).
 \end{split}                                                     \tag{L17.2}
\]
Keep the true quantities to the left on the regular collar and the second choices to the right. Derivatives of the fixed cutoff multiply differences converging to zero. Hence \(V_j-\lambda+1\) is uniformly small in \(C^{85}\) there, \(\partial_\lambda V_j>1/2\) and \(V_j\to V_R\) in those norms on the regular interval. On the common far tail \(V_j=\lambda-d_j(\xi)\), with \(d_j=1-D_j^\sharp|_{\rm tail}\to d\) through \(C^{85}\).

The early clock on the whole reference sheet can be retained literally. It is continuous and strictly increasing in \(\lambda\), though its derivative can vanish at the rough cut. The conformal construction uses only the preceding regular clock and the actual old overlap. If smooth global clocks on the approximating *sheets* are desired, extend \(V_R\) to the left by \(\lambda-1\). Smooth by normalized positive convolution in \(\lambda\) and averaging over small rotations of the direction variable. Convolution preserves monotonicity. Mixing in a vanishing positive multiple of \(\lambda-1\), with weights summing to one, gives strictly positive derivative. Blend to \(v_j^{\rm near}\) on \([2-3c_\ast,2-2c_\ast]\) by the regular convergence. At the other end the vertex expansion is \(V_R=\lambda-1+O(\lambda^3)\), \(\partial_\lambda V_R=1+O(\lambda^2)\), from the centre lapse. One may use exactly \(\lambda-1\) on \([0,h_j]\) and blend to the smoothed clock on \([h_j,2h_j]\) with smoothing scale \(o(h_j^2)\). The cutoff derivative times the defect is \(O(h_j^2)+o(1)\), so positivity persists. This gives globally smooth increasing sheet clocks and convergence in value, also in the stated mixed norms on the regular splice. It does not claim uniform positivity of the clock derivative through the original rough cut, or a global optical product on an individual smooth spacetime merely from prescribing functions on its boundary.

The intrinsic constraint is solved in the marked affine clock, independently of \(V_j\), through the entire regular part as in UE-006 §2. The resulting \(\phi_j,\phi_j'\) agree on an interval with the actual incoming corner values by uniqueness. They are small in deviation through \(C^{84}\), converge through \(C^{83}\), and are \(A_j\lambda+B_j,\ A_j\) on the common tail with \(A_j>1/2\). The uniform lower bound follows on a fixed length by shrinking the initial size after choosing \(L_b\) and the widths. Both shears and their affine derivatives vanish on the terminal half-line. The weighted and unweighted convergence and the stronger affine compactification statements therefore use just the compact intervening interval and convergence of \(A_j,B_j,c_{\infty,j}\). In particular \(\phi_j/\lambda=A_j+B_j(1-\tau)/\tau\) on that tail for \(\tau=\lambda/(1+\lambda)\). The clock choice changes none of those data. If matching a second realization, the original shifted shift, lapse and conformal representative together determine the same angular flow, affine clock and normalized shape. Equation (3) of GC-024 and the common earlier values determine the same full area factor by ODE uniqueness. Equality of the normalized slopes by itself would not imply any such equality.


## 3. Integration at MS-5a0 and throughout the slab

Replace the tail formula in MS-5a0 for this option by
\[
 \begin{gathered}
 g^\sharp=V_0^{-2}g,\quad v=V_j/V_0,\quad x=1-1/v,\quad
 \Omega=1-x,\quad b_0=1/V_0,\qquad v_b=L_b+2,\\
 \lambda^\sharp=\lambda/V_0=v+d_j(\xi)/V_0,\qquad
 \kappa_{\rm ph}=0,\qquad
 \bar\gamma_j=\left[A_j+\frac{\Omega}{V_0}(A_jd_j+B_j)\right]^2c_{\infty,j}
                  \qquad(v\ge v_b).
 \tag{L17.3}
 \end{gathered}
\]
With \(d_j\) close to 1, the compact interval ends strictly after the affine and constant-shape tails start for every retained index. For the reference, \(Ad+B=\sqrt J\), so the last expression reduces to \((\alpha+\Omega/V_0)^2\Theta_\infty^*q\). In the independent mollification it need not have that special form for each approximant. The late cuts given by \(\widetilde v_j=J_j^{-1/2}(A_j\lambda+B_j)\) do have metric \(\widetilde v_j^2\Theta_{\infty,j}^*q\). This is a positive affine reparametrization along each generator on the tail. Leave the actual marking unchanged for measuring convergence and for the null-normal test.

**Input and clocks.** On the remaining compact interval \(\partial_x=v^2\partial_v\), and
\[
 \partial_x^m=\sum_{a=1}^m c_{m,a}v^{m+a}\partial_v^a\quad(m\ge1).
\]
Composition with the inverse of (L17.2) stays small after subtraction of the model, with constants depending on \(v_b\) and the fixed widths, by the lower bound on its derivative. These constants can be large. The identity near \(x=1\) in (L17.3) gives actual smoothness there for each repair. Thus the uniform \(C^{80}\) bound on \(\Omega^2\gamma^\sharp_j-(1+b_0\Omega)^2q\) holds on the entire compactified interval. For the physical clock,
\[
 p=\partial_v\lambda^\sharp=(\partial_\lambda V_j)^{-1},\qquad
 \kappa_{\rm ph}=\partial_v\log p
     =-\frac{\partial_\lambda^2 V_j}{(\partial_\lambda V_j)^2}.
\]
This is \(C^{78}\) small in \(x,\xi\), and exactly zero past \(v_b\). The outgoing expansion is positive by the affine area bound and \(p>0\). The \(v\)-Raychaudhuri equation gives precisely \(\kappa_{\rm ph}\) imposed here. Hence the hierarchy and geometric realization preserve the claimed affine identification once the corner speed is fixed. The nonaffinity calculation does not require the affine origins to be constant in angle.

Take, for example, \(\rho=c_\ast/40\) with \(c_\ast<1/100\). For \(|x|\le\rho\), \(1+3c_\ast/4<V_0/(1-x)<1+5c_\ast/4\) and \(\lambda=1+V_0/(1-x)+O(e)<A_1\). This whole segment is in the true optical overlap. The only incoming labels required from the MS-2 solution here are \(v^+=V_0/(1-x)\) and its lower segment ending at \(u^\sharp=.195\), with ratio \(.195(1-x)<.2\). Neither the scale \(V_b=3\) of that solution nor the old spatial ball is to be enlarged to reach \(v_b\). The latter is used only on the prescribed *outgoing* sheet. In particular (S0), (S0a), (S0b) hold without any extra term from \(d_j\). Indeed \(u=y-f=u^\sharp\) exactly throughout the overlap, and the angular reparametrization is transported constantly on each incoming ray, involving only tangential variables. The old field conversion, \(z,O\), and mixed trace through order 30 are unchanged. Globally \(y|_C=-b_0\) is a choice of incoming affine origin, independent of the angular offset in the outgoing clock. One must keep the fixed \(b_0\) in all model regions and upper boundaries.

**Hierarchy, flux and outputs.** On \(C\), \(\mu=-\Omega^{-3}\kappa_{\rm ph}\) is supported in \(\Omega\ge1/v_b\). Also \(\mathcal D_L l\) from the metric uses two derivatives. On the tail put \(H_j=A_j+\Omega(A_jd_j+B_j)/V_0\). Then \(l=(\partial_x\log H_j)I\) and \(\mathcal D_L l=-l^2\) exactly because \(H_j\) is linear in \(x\). In particular \(W_4=0\) there, with no angular restriction on \(A_jd_j+B_j\). On the compact portion the trace-free optical equation divides by \(\Omega\) with uniformly bounded constants depending on \(v_b\). Thus \(\mu,W_4\) have the \(C^{78}\) bounds, the \(W_3,s\) row has \(C^{77}\), \(W_2,T\) has \(C^{76}\), \(W_1\) has \(C^{75}\) and \(W_0\) has \(C^{74}\). The principal tangential derivatives in each row involve only the preceding fields or the originally supplied metric. The coefficients of the ODEs are regular up to \(x=1\). The \(N^j\) hierarchy costs at most two further tangential derivatives per normal order. Hence it gives all mixed corner and boundary jets through total order 30 uniformly, and through arbitrary fixed order at fixed repair. No application at the endpoint divides by the optical factor there.

These bounds control the ordinary collar with \(x\)-length at most one. They cover in particular the flux on \(C\) in its unshifted frame. At the lower boundary \(u=-b_0+.10\) of the shifted estimates, one has \(y+b_0=.10+f\) in the ordinary collar \(0\le y+b_0\le.25-.06x\), since \(f\) is small. At the upper boundary \(U(x)=.19-.04x\) the strict timelike differential margin in (S12) is unchanged. The small coefficient in the deformation estimate and the regular fields in the correction are measured from the flat model \(R_\ast=1-u\Omega\) in the same unit domain. In particular neither a derivative of the asymptotic angular map nor the offset \(d_j\) multiplies a derivative in the singular direction after the cancellation (S0). They enter only through the regular hierarchy, and those bounds have already been absorbed in the input size. All flux and bootstrap constants in (S3)–(S13) can therefore be taken as before after enlarging the initial constant and decreasing the amplitude. This order is essential. First fix \(a_0,c_\ast,L_b,v_b\), all orders and widths, then choose the seed and finally pass to sufficiently late repairs. There is no claim uniform as \(a_0\downarrow0\) at fixed seed size. No lower bound on a vanishing conformal factor is used in the bulk. The spacelike cut, its inner disk and the reduced conformal Cauchy argument of MS-5e–g use only the resulting \(C^{12},C^{10}\) estimates and the smooth compactified geometry for each fixed filling.

**Restart and endpoint.** At an attained \(X<1\) write \(v_X=(1-X)^{-1}\), \(D=U(X)+f(X,\omega)+b_0\) and \(p_X=\partial_v\lambda^\sharp(v_X,\omega)>0\). In the physical metric take the affine strip clocks
\[
       s=(y+b_0)/D,\qquad
       r=(D/p_X)\big(\lambda^\sharp-\lambda^\sharp(v_X,\omega)\big).
\]
The second is a function on the outgoing face. Its differential *on that face* at the corner is \(D\,dv\), with zero angular piece even when \(\lambda^\sharp(v_X,\cdot)\) is nonconstant. Hence \(\partial_r=D^{-1}\partial_v,\ \partial_s=DN\) there, giving the required pairing and the same torsion boost by \(e_i\log D\). At fixed face \(x=X\) the normal \(dr=D\Omega_X^{-2}dx\) follows by affine normalization and the two optical equations. The formula (S15) for \(ds\) is identical, including \(q_A=(1-s)\partial_A f\), so its derivative on the moving upper rim is strictly negative. A variable additive affine constant in (L17.3) thus has no effect on the sign, the derivative frames at the corner, or the physical strip input. The characteristic data on a short compact interval beyond \(v_X\) are smooth with positive metric, and the outgoing affine clock has speed 1 on the late tail. The continuation uses only a positive width for this individual repair and this attained \(X<1\). It requires no strip width bounded below as \(X\to1\). At \(X=1\) the ordinary high-derivative induction of MS-5d in the unshifted frame uses the regularized endpoint fields on \(C\), with finite bounds at every fixed order for the individual repair. The variable upper section has length bounded above and below and Lipschitz slopes, so the same weighted transport and first-order Sobolev estimates apply. This supplies smoothness of the compactified metric without a physical restart at infinity.

The marked reference \(v\) on \(C\) is exactly \(V_R/V_0\) in the limit by (L17.2). The two null optical labels in the open exterior, when constructed via GC-026c, use this equality in the regular overlap. The verification of that separate graph lemma is independent of the smoothing. For the bounded-length argument of MS-R1, at a large marked affine cut choose an angular critical point of \(d\). There \(dv|_{\rm cut}=0\), and in the common scaled units \(v_{\lambda^\sharp}=1\). The geodesic paired to the marked generator is \(N\) there, with affine length \(b_0+f\) to the omitted \(u=0\). The critical point matters if one uses the marked cuts rather than the fixed optical cuts. For the approximants the all-direction completeness result already covers the normals to every such marked cut.


## 4. Optional finite higher regularity off the omitted front

For the main claim the \(C^{10}\) limit of MS-R1 suffices. For a \(C^N\) version there is an alternative to a direct high lift of the limiting solution. It uses higher finite uniform input on the compact regular pieces. Fix \(J=\max(20,N+8)\), \(P=\max(90,2J+14)\), take regular data through \(P+2\) and smooth the terminal functions uniformly through \(P\), with terminal implicit-function order \(m\ge P+6\). Choose \(k_{\rm MS}\ge8(J+100)\), old ordinary order \(J_{\rm old}\ge2k_{\rm MS}\), increasing the earlier seed reserves accordingly. Then \(\ell=\lfloor k_{\rm MS}/2\rfloor+1\ge P+100\). Rerun the original ray count \(106\to90\to87\) with \(P+30\) in place of \(106\). The differentiated Christoffels through \(P+30\) tangential orders obey the same integrable majorant by the enlarged lower-order reserve. The (M2) argument uses only such derivatives through the rough crossing, and the regular collar and clock conversion cost fewer than the remaining 30 orders.

For \(0<\delta<.04\) work in the **unshifted** \(C\) frame on
\[
 0\le x\le X<1,\qquad -b_0\le y\le f_j(x,\xi)-\delta e^x .
 \tag{L17.4}
\]
At the upper graph \(u=-\delta e^x\), the squared norm of its increasing defining differential is \(-\delta e^x-a+|c|^2\le-\delta e^x/2\) by (S12). The graph has uniformly positive section lengths and bounded Lipschitz constant. Use the fixed old interval \(-\rho\le x\le0\) to justify the first-order embeddings. The ordinary suprema through order four in the unshifted frame are uniform here for each \(\delta\) since \(u\) stays separated from zero. In the hierarchy on \(C\) the metric and clock through \(P\) give \(\mu,W_4\) through \(P-2\), the remaining zero-normal fields through \(P-6\) and the \(a\)-th normal jets through \(P-6-2a\). This covers total order \(J\) with margin. The incoming data in (L17.4) are uniformly regular through \(J\) by the raised MS order and the actual overlap.

Apply the ordinary current induction of MS-5d to (L17.4) through \(J\). At order \(r\ge5\), all but a highest product factor have at most \(\lfloor(r+1)/2\rfloor\) derivatives, at most four for \(r\le8\), at most \(r-4\) for \(r\ge9\). In the latter case take the successive first-order Sobolev embeddings on each scalar jet separately, using only the uniform first derivative of the upper graph. The \(N=\partial_y\) transports and currents with weight \(e^{-M(x+y+b_0)}\) are those of (S14), now with uniform lower bounds on the coefficients of the temporal gain, and uniform initial fluxes. This gives uniform \(H^J\) bounds for each fixed \(\delta\). Ordinary compactness through \(C^{J-4}\) and a diagonal extraction give that regularity of the open exterior in unshifted coordinates. There is no need to know \(J\) derivatives of the omitted front or its graph \(f_j\). To obtain high double-null regularity, use the low-order graph construction for coverage, then regular null geodesic flow and local inversion in these high-order unshifted charts, with at least one derivative for the connection and one for the metric pullback. The resulting order has margin above \(N\).

## 5. Optional exact round raw terminal spheres for every repair

The independent smoothing in (L17.2) gives the stated round foliation. If roundness in the *raw* terminal clock is preferred on every approximant, smooth only the compact \(c,l\) profiles through \(t=1/2\), preserving \(c=q,l=1\) in a neighborhood there. Compose the genuine near germ with the inverse of \(v_j^{\rm near}\) and blend over \(1+2.25c_\ast\le t/r_\ast\le1+2.75c_\ast\), which lies after \(A_1\) and before \(A_2\) by the strict clock margins. Integrate \(d(r_\ast\lambda)/dt=l_j\) and the raw area ODE, using their actual germ values. This gives smooth \(R_{1,j},A_{1,j}\) converging through the chosen implicit-function orders if the earlier regular reserve is increased accordingly. Repeat the GC-024d slope equation for each pair.

Its solution \(f_j\) is smooth. Indeed the slope depends pointwise on \(R_{1,j},A_{1,j}\), the angle and the first and second derivatives of \(f_j\) by smooth dependence in the finite ordinary ODE. The mean denominator of the solved equation is a fixed scalar. The principal part of the linearization is uniformly close to \(\Delta_q\) by the small \(H^{m+2}\) bound and the vanishing slope variation at the model. The solution starts in \(C^{3,\alpha}\). Differentiate the local equation and apply interior elliptic Schauder estimates to its first derivatives in successively smaller regular charts. This gives all orders for each smooth input. The original finite-order convergence follows by the implicit function theorem. Use the same lapse bump. The result has \(A_j=\alpha_j\sqrt{J_j}\), \(A_jd_j+B_j=\sqrt{J_j}\), so the exact compactified tail is \((\alpha_j+\Omega/V_0)^2\Theta_{\infty,j}^*q\). All other checks apply unchanged.

**Audit outcome.** The changed physical length and angularly dependent offset cause no derivative or domain loss under the verified compact mixed-order hypotheses. The genuinely new bookkeeping is (L17.3) and the fixed ordering of the choices. The angular-only applicability question remains subject to the counterexamples in UE-013.

