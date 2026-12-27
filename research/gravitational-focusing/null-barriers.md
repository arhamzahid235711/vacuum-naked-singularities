# Marginal cuts and their motion on incoming cones

The statements GF-001 through GF-004 concern regular null slabs. They use no conjectural statements about collapse. GF-005 identifies the extra input needed to apply them to the characteristic perturbations in Yuwen Zhou's *Trapping the vacuum naked singularity* (2026), denoted by Z below. No completeness assertion follows from these statements. Priority has not been established.

## GF-001. A divergence formula for the marginal cut equation

**Status and hypotheses.** Proved below. Take a null slab $I\times S^2$ with compact parameter interval $I$, no degeneracy of the angular metric, and $C^4$ coefficients in the formulas below. The ambient signature is $(-,+,+,+)$. Use future generator $N=\partial_u$ and transported angles $x$, so $[N,\partial_A]=0$. Let $L$ be the other future null normal on the reference sections, with $\langle L,N\rangle=-2$. Set
\[
 h_{AB}=\langle\partial_A,\partial_B\rangle,\quad
 k_{AB}=\tfrac12\partial_u h_{AB},\quad
 t=\operatorname{tr}_h k,\quad z=\operatorname{tr}_h\chi_L,\quad
 D_NN=\lambda_N N,\quad
 \eta_A=\tfrac12\langle D_A L,N\rangle .
\]
Here $\chi_L(X,Y)=\langle D_X L,Y\rangle$ and $D$ is the spacetime connection. Smaller $u$ means farther out. Angular tensors at different $u$ are identified by transport of the labels $x$. Choose a smooth positive area form $\mu$ on $S^2$. Let
\[
 j=\frac{d\mu_h}{d\mu},\quad A=jh^{-1},\quad
 m(u,x)=\exp\!\int_{u_0}^u(\lambda_N-t/2)(s,x)\,ds .
\]
Write $d_x$ for the differential at fixed $u$ and $[C]_f(x)=C(f(x),x)$. Then for any $C^2$ section $u=f(x)$ its incoming expansion is $[t]_f$. For the other expansion $\theta_+(f)$, with the normalization relative to $N$, one has
\[
 \tfrac12[mj]_f\theta_+(f)=
 \operatorname{div}_{\mu}([a]_f df)+[b]_f\cdot df+[c]_f=:\mathcal F(f),
 \qquad
 a=mA,\quad b=m A(2\eta-d_x\log m),\quad c=\tfrac12 mjz .
 \tag{1}
\]
The divergence in (1) is taken **after** substitution. The principal coefficients are uniformly elliptic on any one compact regular slab. The drift and forcing are bounded independently of the slope of the graph.

**Proof.** The graph tangent fields are $X_A=\partial_A+f_A N$, the first form is $[h]_f$ and its second normal is
$L_f=L+2\nabla_h f+|df|_h^2N$ evaluated at $u=f$. Pairing $D_{X_A}X_B$ with $-L_f$ gives
\[
 (\chi_{L_f})_{AB}=(\chi_L)_{AB}
 +2\nabla^h_{AB}f+2(f_A\eta_B+f_B\eta_A)
 -2(f_Ak_{BC}+f_Bk_{AC})f^C+|df|_h^2 k_{AB}
 +2\lambda_N f_Af_B .
\]
In this formula the connection of $h$ is frozen at constant $u$ before evaluation. Taking the trace gives
\[
 \tfrac12\theta_+(f)=z/2+\Delta_h f+2\eta(\nabla_h f)
 -2 k(\nabla_h f,\nabla_h f)+(t/2+\lambda_N)|df|_h^2 .
\]
The trace for $N$ is unchanged since $D_NN$ is parallel to $N$. Now $\partial_u j=jt$ and $\partial_u A=j(t h^{-1}-2k^{\sharp\sharp})$, so
\[
 j\Delta_h f-2j k(\nabla_h f,\nabla_h f)
 =\operatorname{div}_\mu([A]_f df)-jt |df|_h^2 .
\]
The remaining quadratic coefficient is $(\lambda_N-t/2)A$. The product rule for $[m]_f$ gives (1). This calculation uses no field equation. The frozen expansion formula agrees with Z, Section 14.5, Lemma on expansions of sections.

## GF-002. Existence, compactness, outermost selection and stability

**Status and hypotheses.** Proved here from GF-001 and classical linear elliptic theory. Let $\alpha<\beta$ be $C^2$ graph cuts taking values in $I$, with $\theta_+(\alpha)>0$ and $\theta_+(\beta)<0$. There is a $C^{2,\xi}$ graph $f$ strictly between them with $\theta_+(f)=0$, for some $\xi>0$. It is the unique **outermost** such cut. More precisely, $f\le g$ for every $C^2$ graph $g\ge\alpha$ in the slab satisfying $\theta_+(g)\le0$, even if $g$ crosses $\beta$. In particular the choice is independent of the inner barrier. The principal eigenvalue of outward variation $w\mapsto-D\theta_+(f)[w]$ is nonnegative. If $t<0$ then this is a marginally outer trapped two-sphere with strictly negative ingoing expansion, called a MOTS here. No uniqueness of all MOTSs is assumed or asserted.

The conclusion about all connected closed spacelike surfaces within the slab follows for a spherical base. Projection along generators has injective differential on their tangent planes. A connected compact such surface projects by a covering map to $S^2$, hence is a single graph.

**Proof of weak barrier existence.** It is enough first to have ordered Lipschitz barriers with $\mathcal F(\alpha)\ge0\ge\mathcal F(\beta)$ distributionally. Let $P(w)=\min(\beta,\max(\alpha,w))$ pointwise. For $w\in L^2(\mu)$ solve
\[
 -\operatorname{div}_\mu([a]_{P(w)}dy)-[b]_{P(w)}\cdot dy+K y
 =[c]_{P(w)}+K P(w).
 \tag{2}
\]
Use a fixed smooth background metric to measure norms. If $a\ge a_0>0$ and $|b|\le b_0$, taking $K>1+b_0^2/(2a_0)$ makes the left bilinear form uniformly coercive on $H^1$. The right side is uniformly bounded in $L^\infty$. By Lax–Milgram the solution satisfies a uniform $H^1$ bound. The map $w\mapsto y$ is continuous $L^2\to H^1$. Indeed on an almost everywhere convergent subsequence of inputs, subtract the equations and put the differences of coefficients on the fixed limiting solution. The products of these differences with the fixed gradient tend to zero in $L^2$ by dominated convergence. Coercivity gives strong convergence. Applying this to subsequences proves full continuity. Rellich compactness and Schauder's fixed point theorem on a sufficiently large closed $L^2$ ball give $y=w=f$.

Test the equation minus the upper barrier inequality by $(f-\beta)_+$. Where this function or its gradient is nonzero, $P(f)=\beta$ almost everywhere. Thus the right side cancels and the same coercivity gives $(f-\beta)_+=0$. The lower comparison is identical with $(\alpha-f)_+$. This proves $\alpha\le f\le\beta$, and (2) reduces to $\mathcal F(f)=0$.

**Regularity and compactness.** All graph solutions in a fixed height interval have a uniform $H^1$ bound by testing (2) with $P(f)=f$, using the fixed height bound. In local coordinates, after absorbing the smooth reference density,
\[
 \partial_i(A^{ij}\partial_j f)=H,\qquad
 A^{ij}=A^{ij}(x,f),\qquad H=-B(x,f)\cdot df-C(x,f).
\]
Here $A$ is bounded and elliptic and $H$ is bounded in $L^2$. Interior De Giorgi–Nash estimates with $H\in L^q$, $q>n/2=1$, give a uniform $C^{0,\xi_0}$ bound for some $\xi_0>0$. The standard divergence formulation with a divergence right side gives the same conclusion by first solving $\Delta p=H$ on a disk. Then $p\in W^{2,2}$ locally, so $dp\in L^q$ for every finite $q$. In particular one can use $q>2$ for that formulation.

For clarity, the gain needed before applying Schauder estimates can be seen by freezing $A$, now uniformly Hölder continuous. For a compactly supported localization $y=\chi f$, the equation for $1-\operatorname{div}(A d\,\cdot\,)$ has right side $H_0+\operatorname{div}G$ with $H_0\in L^2$ and $G\in L^\infty$ of compact support. The new derivative terms are multiples of $A df\cdot d\chi$ and $\operatorname{div}(f A d\chi)$. On a small disk extend $A$ outside by its center value $A_*$. The whole-plane operator $1-\operatorname{div}(A_* d\,\cdot\,)$ is an isomorphism $W^{1,p}\to W^{-1,p}$ for $p=2,4$ by constant-coefficient elliptic estimates. The norm of the perturbation is bounded by a constant times $\sup|A-A_*|$, so the inverse is a convergent Neumann series in both spaces. The data lie in their intersection, since $W^{1,4/3}$ embeds locally into $L^2$ in dimension two. The inverses agree there by the common series and smooth approximation. This gives the local $W^{1,4}$ estimate. Consequently $H\in L^4$. Solving $\Delta p=H$ now gives $dp\in C^{0,1/2}$ locally. Interior divergence Schauder estimates give $f\in C^{1,\xi}$ with $0<\xi<\min(\xi_0,1/2)$. Expanding the divergence then gives $C^{2,\xi}$ by the nondivergence Schauder estimates. Further differentiation gives at least $C^{3,\xi}$ with the stated regularity. All bounds are uniform for uniformly elliptic data bounded in the stated coefficient norms on a common compact slab, independent of the derivatives of the barriers. Thus the graph solutions are precompact in $C^2$ and the solution set in a closed height range with fixed weak barriers is closed in $C^2$.

**Selection.** The minimum of two Lipschitz upper barriers is a weak upper barrier. To see this for $g_1,g_2$, test their inequalities with $\phi H_\epsilon(g_2-g_1)$ and $\phi(1-H_\epsilon(g_2-g_1))$, where $\phi\ge0$ and $H_\epsilon$ rises from $0$ to $1$ on $(0,\epsilon)$ with derivative bounded by $2/\epsilon$. In the inequalities for $-\mathcal F\ge0$ the extra term is
\[
 \int \phi H_\epsilon' \big([a]_{g_1} dg_1-[a]_{g_2} dg_2\big)
                      \cdot(dg_2-dg_1)\,d\mu .
\]
Its upper bound is $O(\epsilon)$ by ellipticity, Young's inequality and Lipschitz dependence of $a$ on the height. The other terms converge to those for $\min(g_1,g_2)$. This proves the assertion, including the coincidence set where the gradients agree almost everywhere.

Minimize $\int f\,d\mu$ over the nonempty compact set of solutions between $\alpha$ and $\beta$. Given any upper barrier $g\ge\alpha$ in the slab there is a solution between $\alpha$ and $\min(f,g)$ by the preceding argument. Minimality forces this solution to equal $f$ pointwise. Thus $f\le g$. Strict separation from the original strict barriers follows by evaluating the second-order operator at a first contact. Finally the linearized outward variation has principal part $-2[h^{-1}]_f^{AB}\partial_A\partial_B$ and a positive principal eigenfunction $\phi$ by the scalar elliptic principal eigenvalue theorem. A negative principal eigenvalue would make $f-\epsilon\phi$ a strict upper barrier for all small positive $\epsilon$, contradicting outermost selection. This proves GF-002.

**Inputs used.** Standard linear results include Lax–Milgram, compact Sobolev embedding, Schauder's fixed point theorem, the scalar interior Hölder estimates for elliptic divergence form (Gilbarg–Trudinger, Chapter 8), constant coefficient $L^p$ estimates, the two interior Schauder estimates, and the principal eigenfunction theorem. The computation does not require the curvature inequalities (1.3) or (1.5) of Roesch–Scheuer, arXiv:2103.16402v1. Their Theorems 1.1 and 1.2 give a different conclusion including long-time convergence of mean curvature flow. An–Wu, arXiv:2609.04723v1, Corollary 5.7, uses matter focusing for that flow. In vacuum the left side of (1.5) vanishes.

## GF-003. Motion and area, including jumps

**Status and hypotheses.** Proved here using GF-002 and the null convergence condition $\operatorname{Ric}(X,X)\ge0$ for null $X$. Let the regular incoming slabs be parameterized by an optical coordinate $v$ increasing to the future away from generators. They form a smooth compact product block in a spacetime, with a slightly larger regular neighborhood for local geodesic flow. Assume $C^6$ metric and adapted coordinates, with $N=\partial_u$ on every slab, continuous strict barriers $\alpha_v<\beta_v$ depending continuously on $v$ in $C^2$, and $t<0$ throughout the block. Smaller $u$ again means farther out. Write $f_v$ for the outermost cuts selected by GF-002. One can also use a fixed outer barrier at the initial endpoint of $I$ if the geometry extends inward with the stated regularity. Only an interior neighborhood of the selected leaves is needed for geodesic flow.

Then the following hold on the parameter interval.

1. The sets $u\ge f_v(x)$ are preserved along future causal curves while they stay in the block. A future timelike curve from a leaf lies strictly to its interior at later values of $v$. In particular the union of the leaves is achronal relative to this block.
2. The map $v\mapsto f_v$ is right continuous in $C^2$ and has $C^2$ left limits. At a jump $f_{v-}\ge f_v$ and the left limit is another MOTS. There are at most countably many jumps.
3. The area of the selected cuts is nondecreasing. A jump gives strict increase relative to its left limit.

**Proof.** The height bound and GF-002 give uniform estimates for $f_v$ and precompactness in $C^2$, including when the ambient coefficients vary. Every limit at $v$ is a solution between $\alpha_v$ and $\beta_v$, hence pointwise at least $f_v$. Strict comparison with the two barriers gives a uniform positive gap on a compact parameter interval. Otherwise a subsequential limiting solution would touch a strict barrier.

For each leaf use its future outward null normals to generate a null hypersurface to the next incoming slices. For $0\le h\le h_0$ its cuts at $v+h$ are graphs $g_{v,h}$, with
\[
 g_{v,0}=f_v,\qquad \|g_{v,h}-f_v\|_{C^0}\le C h,\qquad
 \alpha_{v+h}<g_{v,h}<\beta_{v+h}.
\]
Here $h_0>0$ and $C$ can be chosen uniformly. Indeed, initially $dv(L_f)=dv(L)>0$ is bounded below on the compact block by transversality. The outgoing geodesic congruence has uniformly bounded initial velocities and angular derivatives by the $C^{3,\xi}$ estimates of GF-002. In a sufficiently small uniform interval the angular projection of each cut is $C^1$ close to the identity and a diffeomorphism, while $v$ stays a regular parameter. The barrier gap and continuity give the displayed inequalities. Orthogonality of the generating null geodesics to all the sections follows by differentiating their pairing with the variation fields. For affine parameter $s$ along these geodesics,
\[
 \partial_s\theta=-\tfrac12\theta^2-|\hat\chi|^2-\operatorname{Ric}(\dot\gamma,\dot\gamma)\le0,\qquad\theta(0)=0 .
\]
Consequently $\theta_+(g_{v,h})\le0$, since positive rescaling preserves its sign. GF-002 gives the one-sided comparison
\[
 f_{v+h}\le g_{v,h}\le f_v+C h. \tag{3}
\]
No reverse comparison or global uniqueness of MOTSs is needed.

For the causal conclusion, on the outgoing hypersurface the covector $d(u-g_{v,h}(x))$, with $h$ now the variable $v'-v$, is null, evaluates to $1$ on $N$, and is nonnegative on every future causal vector. Hence the region above this null graph is locally preserved. Explicitly, write $\rho=u-g_{v,v'-v}(x)$. In a tubular neighborhood, evaluation of $d\rho$ on unit future causal vectors is bounded below by $-C'|\rho|$. To see this, use a local smooth orthonormal frame for the Lorentzian metric and transport the same frame components to the point on the graph with identical $(v',x)$. Causality is preserved, the pairing there is nonnegative, and the variation of the pairing is bounded by $C'|\rho|$ with respect to any smooth auxiliary Riemannian arclength. The negative part of $\rho$ stays zero by Grönwall. For a timelike vector the pairing on the boundary is positive, giving strict separation after departure, and positive $\rho$ cannot decay to zero during the interval by the same inequality. Combining with (3) and subdividing the $v$-range gives the assertion. A causal segment at constant $v$ is directed along $N$ and also preserves the order.

At each fixed angular label, (3) makes $f_v(x)-Cv$ nonincreasing, by subdivision. Pointwise right limits are therefore at most $f_v$ and left limits at least $f_v$. The preceding compactness and outermost argument give equality on the right and $C^2$ convergence of both one-sided limits, since every subsequential limit has the same pointwise values. A strict jump somewhere is registered at a point of any countable dense set of angular labels, so there are at most countably many jump times.

Finally the area of the cut $g_{v,h}$ differs from that of $f_v$ by $O(h^2)$ uniformly. Its first affine variation vanishes, and $\partial_s\theta$ stays uniformly bounded on the short geodesic interval by regularity and the uniform congruence bounds. Even with angularly varying affine time $s(x)=O(h)$ the area density is the transported one, since adding a generator to the tangents does not change the first form. On the incoming slice $\partial_u j=tj<0$. Thus (3) shows
\[
 |S_{f_{v+h}}|\ \ge\ |S_{g_{v,h}}|\ \ge\ |S_{f_v}|-C''h^2 .
\]
Subdividing any fixed interval into arbitrarily small equal steps proves area monotonicity. Strict increase at a jump follows by integrating the strictly decreasing density $j$ at $f_{v-}$ and $f_v$.

**Scope and sources.** The smooth null comparison argument is closely related to An–He, arXiv:2312.15666v1, Definition 4.1 and Section 4. Andersson–Mars–Metzger–Simon, arXiv:0811.4721v2, Sections 3 and 6, give causal and jump results for outermost MOTSs on spacelike slices. The present proof uses one-sided selection on incoming *null* slices and allows jumps without imposing global uniqueness or a strictly positive stability eigenvalue. This is local to the controlled block. It gives no assertion about a causal curve after it leaves that block.

## GF-004. A strict stability criterion for spacelike motion

**Status and hypotheses.** Proved directly. In the setting of GF-003 suppose the principal eigenvalue is positive at $v_0$ and $|\hat\chi_{L_f}|^2+\operatorname{Ric}(L_f,L_f)$ is positive somewhere on this leaf. There is a local smooth branch in the available finite differentiability class, with a strictly spacelike union and strictly increasing area toward larger $v$. This branch agrees with the outermost choice near $v_0$. If the focusing term merely has nonnegative sign, the corresponding conclusion at a leaf is spacelike or null.

**Proof.** The operator $P=-D\theta_+(f)$ is invertible by strict positivity of its principal eigenvalue, the maximum principle and index zero. The last follows by elliptic Fredholm theory or homotopy of the principal coefficients to the round Laplacian. The implicit function theorem on $C^{2,\xi}\to C^{0,\xi}$ gives a branch. Uniform compactness in a slightly stronger Hölder space is available by GF-002. Along any sequence approaching $v_0$, the outermost cuts are bounded above by this branch and all their limits are at least $f_{v_0}$, so they converge in the implicit function topology and coincide with the branch.

The normal part of the branch velocity is $a L_f-bN$, where $a=1/dv(L_f)>0$. A variation with velocity $a L_f$ is obtained by taking affine cuts $s=ha(x)$ of the outgoing null hypersurface from the leaf. The first variation of $\theta_+$ is $-a(|\hat\chi_{L_f}|^2+\operatorname{Ric}(L_f,L_f))$ by Raychaudhuri. The change in normalization contributes a multiple of $\theta_+=0$. Tangential variations also vanish since the expansion is identically zero. Differentiating the MOTS equation therefore gives
\[
 P b = a\big(|\hat\chi_{L_f}|^2+\operatorname{Ric}(L_f,L_f)\big).
\]
Conjugation by the positive principal eigenfunction and the strong minimum principle give $b>0$ unless the right side vanishes identically, when $b=0$. The squared norm of the normal velocity is $4ab$ and its integrated area variation is $-\int b\,t\,d\mu_{S_f}$. These give the conclusions. See also Andersson–Mars–Simon, arXiv:0704.2889v2, for strictly stable marginal tubes.

## GF-005. From the estimates of Z to long intervals of outermost marginal cuts

**Status.** The implication below is proved from explicitly listed local estimates. For the original twisted self-similar examples the application remains conditional on these inputs from Z, including its corrected background assumptions. The extension in the $v$ variable and the marginal cuts do not require extending the solution rectangle or changing its pulse.

**Precise setting.** Use the regular outgoing coordinate of Z, equal to $\hat v$ on the outgoing cone. Put $r=-u$, $R=-U_1$, $k=2\kappa>0$, $\beta_0=k/10$, and write $\delta_0$ for the total loss denoted by $\varsigma'$ in Z. Only
\[
 0<\delta_0<e_*\le k/20,\qquad
 V_1=\epsilon'_1 R^{1+\beta_0},\qquad V_*=c_* R^{1+e_*}
 \tag{4}
\]
are needed, with $c_*,\epsilon'_1>0$ fixed. In Z, Section 3, Step 13, the latter equality holds for all sufficiently small $R$ because the other branch in $2V_*=\min(v_0,\epsilon_1(-U^\sharp)^{1+e_*})$ has $v_0=c'R^q$ with $q<1$ and $-U^\sharp$ a fixed multiple of $R$. Write
\[
 N=\partial_u+b,\quad L=\Omega^{-2}\partial_v,\quad
 z=\Omega^{-1}\operatorname{tr}\chi,\quad t=\Omega\operatorname{tr}\underline\chi .
\]
All quantities on the right use Z's frame. Let $h_1$ be a fixed smooth angular function with $\Delta_{\mathbb S^2}h_1=-1$ outside a fixed closed latitude strip $T'$. Define $\phi=4h_1$ and put
\[
 c_-=\exp(-\max\phi),\qquad c_+=\exp(-\min\phi),\qquad
 J_R=[c_-R,c_+R] .
\]
One may take the constants of Z (where the negative part is used for $\min\phi$). We use the following hypotheses on the regular vacuum block $c_-R\le r\le1$, $V_1\le v\le V_*$. The metric in the coordinates $(u,v,\theta)$ is at least $C^7$ there, with one-sided regularity at its endpoints. Its angular metric is $h$.

* Uniformly, $h/r^2$ is comparable to the round metric, $rt\le-1$, $\Omega^2\asymp r^k$, and $rz/2\le1.05$. In addition, for some smooth $\Delta\ge1$ and $\widetilde\Omega>0$,
\[
 |r\Omega\operatorname{tr}\chi-r^k\widetilde\Omega^2\Delta|
 \le C v r^{-1-\delta_0} .
 \tag{5}
\]
* In the original angular labels, $z$ is nonincreasing in $v$ at fixed $(u,\theta)$. On $v=V_1$ and $r\in J_R$ one has $rz/2\le-\Lambda$ throughout a fixed slightly enlarged strip $T''\supset T'$, with $\Lambda>1+\max|\Delta_{\mathbb S^2}\phi|$. It suffices to have a margin of $1$.
* On $J_R$ let $x$ be the angles transported by $N$ separately at each $v$, equal to $\theta$ at $r=R$. The image of $T'$ stays in $T''$. Write $\gamma=h/r^2$ in the transported angles, $\mathring k=k_N-\tfrac12 t h$ for the trace-free part of $k_N=\tfrac12\mathcal L_Nh$, and $\lambda_N=-4\Omega\underline\omega$. The following quantities are small compared to constants depending only on $\phi$ and the margins above,
\[
 \|\gamma-\mathring\gamma\|_{C^1_x},
 \quad |rt+2|+r|\lambda_N|+r|\mathring k|_h+r|\eta|_h .
 \tag{6}
\]
Here $\mathring\gamma$ is round. The precise degree of smallness is any bound making the error in (7) below at most $1/2$.

**Conclusion.** For all sufficiently small $R$, every $V_1\le v\le V_*$ admits a strictly trapped sphere and an outermost stable marginally outer trapped sphere. The latter lies in
\[
 c_-R\le -u\le v^{1/(1+2k)} .
\]
The outermost spheres form a family as in GF-003, with areas between fixed positive multiples of $R^2$ and $v^{2/(1+2k)}$, respectively. Its logarithmic length $\log(V_*/V_1)$ tends to infinity as $R\downarrow0$, and all these spheres approach the singular corner in the coordinates. The outgoing cones and solutions for different $R$ may be different.

**Proof.** Form the same graph $u=-R e^{-\phi(x)}$ at every $v$, transporting the angle $x$ again on each incoming hypersurface. The frozen formula of GF-001 gives on that graph
\[
 \tfrac12 r\theta_+
 =rz/2+\Delta_{\mathring\gamma}\phi+\mathcal E,\qquad
 |\mathcal E|\le C_\phi\big(\|\gamma-\mathring\gamma\|_{C^1}
    +|rt+2|+r|\lambda_N|+r|\mathring k|_h+r|\eta|_h\big).
 \tag{7}
\]
In fact the quadratic scalar coefficient in $\gamma$ is $-1-rt/2+r\lambda_N$, and the other quadratic term is $-2r^{-1}\mathring k(\nabla_\gamma\phi,\nabla_\gamma\phi)$. Off $T'$ the upper bound is $1.05-4+1/2<0$. On $T'$, first follow the transported label to $\theta\in T''$ on the cut. Compare $z$ there to $z(u,V_1,\theta)$ at the **same original angle** and $u$, obtaining $-\Lambda+\max|\Delta_{\mathring\gamma}\phi|+1/2<0$. This proves strict trapping on the entire interval. It avoids any comparison of the angular shifts between distant incoming slices.

For $r\ge v^{1/(1+2k)}$, (5) gives a positive $z$ since
\[
 v r^{-1-\delta_0-k}\le v^{(k-\delta_0)/(1+2k)}=o(1).
\]
Also $v^{1/(1+2k)}/R\to\infty$ uniformly for $v\ge V_1$. Apply GF-002 with outer cut $u=-v^{1/(1+2k)}$ and the strictly trapped graph as inner cut. Any weakly outer trapped graph on this incoming slab lies above the outer cut. Otherwise its minimum $u$ would occur among the positive-expansion levels and the nonnegative Laplacian at that point would force $\theta_+>0$. Thus the selection is outermost on the full regular block. GF-003 applies on $[V_1,V_*]$, using (4) and regularity. The area is bounded above by that of the outer level and below by that of $r=c_-R$, since $\partial_u j=tj<0$. The assumed metric comparison is used on **constant $u$** levels only. This avoids any uniform estimate for the distorted angular coordinates along the whole slab. Finally (4) gives
$\log(V_*/V_1)=\log(c_*/\epsilon_1')+(\beta_0-e_*)\log(1/R)$.

**Verification of the reduction to Z.** This paragraph checks exactly where the preceding assumptions occur in Z's source. It does not independently certify Z's long characteristic PDE construction.

* The required regularity is included in the proposition on existence in Section 11 and the discussion of regularity at the beginning of Section 14.4, with $N_{\rm LR}\ge11$. The sign bound for $t$ is the proof of (H4) of the trapped surface proposition extended to the whole rectangle, using the deviation lemma (label $\texttt{lem:s14-iota}$). The same lemma gives metric comparison and lapse bounds. Section 2's corner bound (label $\texttt{lem:s2-corner}$) gives $\Delta=2+O(\varepsilon)$ uniformly. The hypotheses in Z include explicit smallness for this quantity. Estimate (5) follows by adding the two bounds for $\Omega\operatorname{tr}\chi$ in Section 7, the lemma on the approximate solution, part (3), and the corollary on pointwise bounds, part (2). They bound the respective errors after multiplication by $r$ by $C(v/r)r^{-2\varsigma}$ and $C(v/r)^{N+3/4}r^{-\delta_0}$ with $2\varsigma\le\delta_0$. Here $r(\Omega\operatorname{tr}\chi)|_{v=0}=r^k\widetilde\Omega^2\Delta$. The same bounds apply to the robust-data construction of Section 16 by its uniformity lemma.
* Raychaudhuri is Z's equation with label $\texttt{eq:s14-EY}$, and the stronger sign on $T''$ at $V_1$ is the focusing proposition (b). Choose $T'$ and $T''$ by the widths $0.5 r_0$ and $0.502 r_0$, respectively. In the robust case use the focusing lemma of Section 16, part (3). For $R$ small the quantitative focusing estimate yields any fixed $\Lambda$, as its negative term grows as a strictly negative power of $R$. Alternatively Z's $\Lambda_1$ already includes the required margin.
* For (6), the argument for (H2) and the generator displacement in Section 14.6 work uniformly on $[V_1,V_*]$. Indeed at $r=R$ the normalized angular metric differs in $C^1$ from $\gamma_0$ by $O(V_* R^{-1-\delta_0})=O(R^{e_*-\delta_0})$ by the deviation lemma and scaling to the fixed sphere. The same bound holds for deviations of the scale-normalized incoming coefficients and their first angular derivatives on $J_R$. The frozen values of $rt+2,r\lambda_N,r\mathring k,r\eta$ in their normalized norms and the angular derivatives of the first and third of these are $O(\varepsilon^{1-\delta_{\rm R}})$. Transporting $\gamma$ by $\partial_\tau\gamma=2r^{-1}\mathring k+(rt+2)\gamma$, $\tau=-\log r$, over the fixed length $\log(c_+/c_-)$ and differentiating once gives (6) by Grönwall. This uses the small background threshold depending on $\phi$, followed by small $R$. The latitude drift rate on this fixed slab is at most $7\varepsilon^2\gamma_{\rm seed}^2+13V_* (c_-R)^{k-1}$ by Z's shift and strip lemmas. The second term tends to zero, so the drift bound follows by the fixed threshold for $\varepsilon$ with a margin, or by tightening this threshold before choosing $R$. These checks are independent of derivatives in the $v$ direction.
* The open dense sets of Section 16 can be formed by restricting the union to arbitrarily small $R$ since density uses a limit as $R\downarrow0$. For each $j$, further require $V_*^{1/(1+2k)}<1/j$ and $V_*/V_1>j$. Both conditions hold for all sufficiently small $R$, and all constants needed above are uniform on the robust ball by the uniformity lemma of that section. Baire intersection therefore gives the same strengthened local conclusion for a residual subset in its outgoing-data space, conditional on Z's robust estimates. Identifying all the rectangles as portions of a common development needs the corresponding uniqueness input. This argument gives no uniform width between the separated intervals for a fixed generic datum.

**Dependencies and limitations.** Z is the 2026 AI-assisted manuscript at [OctopusTide/vacuum-naked-singularities](https://github.com/OctopusTide/vacuum-naked-singularities), in particular the files for Sections 2, 3, 7, 11, 14, 16 and 21. Its standing assumption (c) invokes corrected versions of the Rodnianski–Shlapentokh-Rothman statements, especially corner and shear-profile data. The implications above do not identify the corrected family with every solution of the original papers. No global apparent horizon, event horizon, or completion of future null infinity is deduced.

