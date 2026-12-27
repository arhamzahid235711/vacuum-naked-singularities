# MS-5a–d. Uniform advance to a regular hyperboloidal cut

**Claim under specified data hypotheses.** Consider the actual smooth central solution of MS-2 and MS-4, scaled by a constant so the incoming join is $v=1$. Let $C$ be the marked outgoing cone, $b_0$ its nominal affine depth in the scaled model ($.9<b_0<1$). Retain the old optical function $v$ in an actual overlap about $v=1$ and prescribe it monotonically on $C$ farther out, affine with respect to the physical metric past a fixed $v_b$. Take $x=1-1/v$, $\Omega=1-x$. Use a common fixed angular atlas on $C$, propagated on its generators. Require the following bounds with size $\varepsilon$.

* On $C$ from $x=0$ onwards, $\Omega^2$ times its physical cut metric is $C^{80}$ close to $(1+b_0\Omega)^2q$ with this size, including the endpoint. Its physical nonaffinity for $\partial_v$ is $C^{78}$ small and zero beyond $v_b$. The physical end is shear-free there. The intrinsic area equation holds. Smoothness through $x=1$ of these data is assumed for each individual repair. Uniform smallness is required only at the indicated orders.
* On a fixed interval $-\rho\le x\le\rho$ of overlap, on the $C$ side of the spatial slice through the outgoing front and up to $u=.195$, take the MS-2 estimates with a finite reserve, say $k\ge240$. More precisely the entire incoming segment **from** $C$ up to that upper cut is supplied in this interval. Use a fixed neighborhood of the corner regular in ordinary derivatives, up to order $80$, with the same smallness after subtraction of the model. Require also the $C^{80}$ order in the change to propagated angle labels there. On the front the incoming affine origin and screen alignment are those of MS-2f.
* All sheets and fields are smooth for each fixed filling. The old metric solves the vacuum equations. The proposed $C$ data agree with it on an open overlap, including the clock there. This last condition supplies the corner values, all compatibility conditions, and the initial transverse derivatives. No prescription of independent transverse jets at infinity is made.

For sufficiently small $\varepsilon$, with threshold depending on these fixed charts, overlap and $v_b$, one obtains a vacuum region from $C$ up to $u=U(x)=.19-.04x$ for $0\le x<1$. The optical compactification $\bar g=\Omega^2g$ extends smoothly to $x=1$ for this individual repair, at least through $u=.14$. There $\bar g$ is nondegenerate. Throughout $.04\le u\le.13$, $\bar g$ and $\Omega^{-1}C[\bar g]$ have the respective $C^{12}, C^{10}$ smallness of MS-5e uniformly in the filling. Here and in the proof a smallness statement about a metric is made after subtraction of its model. The conclusion is an existence and estimate assertion with these incoming and outgoing inputs, independent of the comparison with the limiting background. The proof below is submitted for a fresh audit.

## MS-5a. Initial geometry and the outer collar

Use the equations and notation (1)–(6) of GC-012 with the real and spin frames of MS-2. In particular the unphysical incoming affine gradient is $N=-2\bar\nabla x=-2\nabla_g v$. Set $Ny=1,\ y|_C=-b_0$, transport the angular labels from $C$ along $N$, and first use a frame with $e_i^0$ tangent and orthonormal on the $x$ cuts of $C$ and $L^0=\partial_x$ there, extended by parallel propagation along $N$. Choose the screen orientation by positive square root from a fixed round frame. Superscript zero here denotes the **physical choice of frame in the unphysical metric adapted to $C$**, before any null rotation. In the model use $R=1-y\Omega$. The model $C$ frame fields are $\partial_y,\partial_x,R^{-1}\mathring e_i$. The model Schouten components are $T=I/(2R),\ s=\mu=0$ and the outgoing second form is $l=y I/R$. Here $s_i=S_{Li},\mu=S_{LL}$ in GC-012. We use $W_h$ for the spin curvature components of $d=\Omega^{-1}C[\bar g]$. The optical equations are regular at $x=1$.

Indeed the Hessian equation is $\nabla N=-2\Omega S$, so $S_{aN}=0$ and the Cotton equation gives
\[
 NT_{ij}=\tfrac12 d_{NjNi}+2\Omega T_{ik}T_{kj},\quad
 Ns_i=\tfrac12 d_{NiNL}+2\Omega s_k T_{ki},\quad
 N\mu=\tfrac12 d_{NLNL}+2\Omega|s|^2.                     \tag{S1}
\]
Together with (G2) for the frame and its connection, with $\bar R=\Omega d+\bar g\owedge S$, these are transport equations along $\partial_y$ with no derivatives on the right. On the overlap the bound for $S$ follows from $\nabla N$ since $\Omega$ is bounded below. The front-parallel frame rescales from the old one by $L=\Omega^{-2}L_{\rm phys}, e_i=\Omega^{-1}e_i^{\rm phys},N=N_{\rm phys}$. Thus rescaling an incoming shape adds only the known scalar and regular factors. Other coefficients are obtained by the conformal connection formula
\[
 \bar\nabla_XY=\nabla^g_XY+X(\log\Omega)Y+Y(\log\Omega)X
      -g(X,Y)\nabla^g\log\Omega .
\]
Here $e_i\Omega=N\Omega=0$ and $L\Omega=-1$. The $l_{Li}$ vanishing weight is preserved since it is a multiple of the physical $l_{Li}$. These formulas preserve the lower-order conormal bounds, including those for the additional angular derivatives of the incoming and outgoing shear. The transported angle change on the overlap is a function only of $x,\omega$, $O(\varepsilon)$ in the regular collar norms. So is the change of the unshifted affine origin relative to $C$. It cancels in $u$ after subtracting the front value. All initial traces through order 30 needed below follow from the indicated reserve, using the old incoming flux or one-dimensional Sobolev in $v$ at fixed $u/v$ and two angular derivatives. In particular the initial weighted integral on $W_0$ comes from a mixed norm, without estimating it by a borderline pointwise power.

### The hierarchy on $C$

Write the frames without superscripts for this calculation. There $L=\partial_x$, $e_i$ and $l$ are determined by the prescribed cut metric, and $l_{Li}=0$. In particular $l$ is half the generator derivative of the cut metric in the tangent frames. The angular screen connection is the cut connection, and $P_{Lij}$ is determined by $[L,e_i]=(P_{Lij}-l_{ij})e_j$. If $\kappa_{\rm ph}$ is the nonaffinity for the physical $\partial_v$, then $\kappa=\Omega^{-2}\kappa_{\rm ph}=-\Omega\mu$. The resulting $\mu$ vanishes on the affine tail. The trace-free optical equation
\[
 \mathcal D_L l=-\Omega\mu\,l-l^2-\Omega d_{\cdot L\cdot L}-\mu I
\]
determines $W_4$ by division only on the compact part with $\Omega\ge1/v_b$. On the tail $\widehat l=0$ gives $W_4=0$. The trace is the imposed area equation. In the Bianchi first rows of MS-2a, $C_L=0$ on this sheet. In order $h=3,2,1,0$ use the following ODEs on the generators.

1. Solve for $(W_3,s_i)$ by the row $h=3$ and $\mathcal D_Ls_i=e_i\mu-2l_{ij}s_j+\tfrac12d_{NLLi}$. The curvature on the right has index three. In row three $B_L=-\Omega(s_1+i s_2)$, $A_m$ uses $s$ and the known screen connection, and $A_L,C_m$ are already known. There is no $T$ term since its coefficient $4-(h+1)$ vanishes.
2. Solve for $(W_2,T)$ by row two and
\[
 \mathcal D_L T_{ij}
   =\mathcal D_i s_j-h_j s_i-l_{ik}T_{kj}
          +\Omega \mu T_{ij}+\tfrac12 d_{NjLi}.                 \tag{S2}
\]
This follows directly from Cotton using $n_{Li}=-2h_i$ and $n_{ij}=-2\Omega T_{ij}$. Here the mixed curvature has index two. The remaining incoming term in row two is $-B_m W_4$ with $B_m=-\Omega T(m,m)$. Again these are linear equations with supplied coefficients.
3. Rows one and zero in turn give $W_1,W_0$. In each row angular differentiation hits only the previous, already determined field. Corner values of all these fields come from the overlap.

Each step costs at most one angular derivative, and the first two derivatives of the original free fields were enough to start. Differentiating each ODE in angles and then solving for time derivatives gives $C^{74}$ differences $O(\varepsilon)$ from the model or smaller at the corresponding earlier steps, with constants depending on the fixed interval and the cutoff at $v_b$. This is an estimate of the actual fields along any existing segment. The same regular hierarchy extends their values to the whole prescribed sheet by ODE existence.

All normal jets there are also determined. For normal order $j\ge1$ first take $N^{j-1}$ of (S1) and (G2), which gives $N^j$ of the Schouten, frame and connection variables from lower jets. In the equations for $N^j W_{h+1}$, use $N^{j-1}$ of the second rows of MS-2a. The coefficient of $N$ in $m$ vanishes on $C$, so only lower normal jets are involved, with at most one angular derivative. Finally commute $N^j$ through the $LW_0$ equation. Since $L=\partial_x$ on $C$ and $m$ is tangent there, the leading derivative is $\partial_x N^jW_0$ and the only new angular derivative is on $N^jW_1$, already known. A single derivative of the $N$ coefficient of $L$ multiplies $N^jW_0$. All other terms use the computed jets or lower jets, with at most $j$ derivatives of frame coefficients. Solve this linear equation from the corner. It costs at most two tangential derivatives per normal order, counting also the one to form $N^jW_1$. In particular for $j\le30$ control through tangential order $74-2j$ suffices for every mixed jet of total order 30. The resulting differences are $O(\varepsilon)$. At any higher finite order the same procedure gives a finite bound depending on the repair.


### Regular collar estimate

Work on an existing slab $0\le x\le X\le1$, on $-b_0\le y\le-b_0+.25-.06x$. Use unshifted coordinates and the $C$ frame. Let $F$ collect the frame components, connection and Schouten in this frame and let $\Delta F$ denote their model differences. Use all ordinary coordinate derivatives up to $j=30$ in a fixed finite angular atlas. Bootstrap the spacetime $L^2$ derivatives of $W$ and $L^2_xL^\infty_yL^2_\omega$ derivatives of $\Delta F$, their low supremum norms through order $16$, and the regularity and coordinate margins, at size $\varepsilon^{3/4}$ for the differences. Include the small old interval $[-\rho,0]$, shrinking $\rho$ so the same regularity holds there. The model metric is nondegenerate and $dy+.06\,dx$ is future timelike as a time differential. Hence the upper boundary has nonnegative outgoing flux.

Denote the squared integral over the $y,\omega$ section at $x$ of all derivatives of $W$ through order $j$ by $D_j(x)$. The transport equations (S1), (G2) imply
\[
 \sum_{|I|\le j}\sup_y\|\partial^I\Delta F(x,y)\|_{L^2_\omega}
       \le C(\varepsilon+D_j(x)^{1/2}).                          \tag{S3}
\]
In fact after differentiation the linear coefficients of $\partial^I\Delta F$ are bounded. Each product has one possible factor above order 16, with the others in supremum. The initial values on $C$ have the jet bounds just proved. Integrate in $y$ with Gronwall and use Cauchy–Schwarz on its fixed length. These estimates allow arbitrary $x$ derivatives through the total order because $[\partial_y,\partial_x]=0$.

Use all four Bianchi currents (4) of MS-2b without correction and with unit row weights on each differentiated field. Derivatives of coefficients of $L,m$ in a principal commutator leave at most $j$ derivatives on curvature. Assign the highest derivative to $L^2$ and the others to supremum as above. By (S3) the integrated absolute error in the divergence on any section is at most $C(D_j(x)+\varepsilon^2)$, including all connection terms, model commutators, and derivatives of angular partitions. For the partitions one can use local derivatives in patches with nonnegative cutoffs summing to one and estimate the differentiated cutoff terms by the **sum** of all component norms. Different patch components and their derivatives transform by smooth fixed frame transitions up to lower orders, since our screen orientation was prescribed by the positive square root. Hence this sum is controlled by the partitioned quadratic form with a fixed constant. Multiply by $\exp[-M(x+y+b_0)]$. The derivative of the weight supplies a negative multiple $-c M$ of the weighted full density because $dx+dy$ is strictly temporal. To justify absorption without a large weight ratio in (S3), put $e^{-M(y+b_0)/2}$ on each high factor in the transport argument. The resulting additional transport coefficient is $-M/2$, favorable on forward integration. The integrated divergence errors are therefore bounded with the same $C$ independently of $M\ge1$ using the weighted section norms. The incoming boundary fluxes at $x=0$ and $C$ cost $O(\varepsilon^2)$ by the initial bounds. Choose $M$ large enough first. Integration gives $\int_0^X D_j(x)\,dx\le C_M\varepsilon^2$ and (S3) gives the corresponding integrated geometry estimates. Ordinary Sobolev improves the lower suprema, with constants independent of $X$ by using the earlier fixed overlap and the uniformly sized sections with affine upper boundary. This proves the collar improvement to $O(\varepsilon)$ as long as the solution exists. In particular in this collar all derivatives through order 26 of the fields are small after model subtraction. The full case $X=1$ will follow by the continuation argument.

## MS-5b. Uniform curvature control in the shifted slab

Let the outgoing front be propagated from its old cut, as a graph $y=f(x,\omega)$, and put $u=y-f$. Rotate the $C$ frame by (G7) with parameters $z_i(x,\omega)$ to make $e_i$ tangent to the front cuts and $L$ its generator there. All these prescriptions have an open initial range by smoothness. The member $C$ of the boundary now lies at $u=-b_0-f$. In the main estimates use
\[
 -b_0+.10\le u\le U(x),\qquad 0\le x\le X .
\]
The lower boundary is strictly inside the regular collar. Full spheres are available up to both ends. For small shifts, $du-U'\,dx$ is a future increasing timelike differential and $dx$ a future increasing null differential. In fact the inverse norm of $du-U'\,dx$ is $U'-a+|c|^2$, where the frame coefficients are $L=\partial_x+b^A\partial_A+aN$, $e_i=E_i^A\partial_A+c_iN$. Keep an earlier overlap $-\rho\le x\le0$ of fixed length for one-dimensional Sobolev, decreasing it so $U(x)<.195$ there.

Set $w=|u|,\ p=2/3,\ d_0=1/6,\ k_s=24,\ \ell_s=13$. Write $D$ for words in $\partial_x,u\partial_u,\partial_\omega$, and $S_j,M_j$ for the sums of $L^2_{x,u,\omega}$ and $L^2_x L^\infty_u L^2_\omega$ norms through $j$ words. Weights are placed outside derivatives. Use the product rules of MS-2f with $x$ in place of $v$. Low derivatives of an $M_{k_s}$ bound through $\ell_s+2$ have supremum bounds by two angular and one $x$ derivative. Use the fixed earlier interval for all these embeddings, either at fixed $u$ or after scaling $u$ by the smooth positive upper endpoint on the positive part. Only conormal derivatives occur. Let $B=\varepsilon^{3/4}$. Bootstrap the following at size $B$ on each existing interval, allowing fixed equivalence constants between sums of components.

1. Use the curvature bounds (7)–(8) of MS-2d with the new variables, in particular the mixed $L^\infty_xL^2_uL^\infty_\omega$ bound on $w^{2/3}D^{\le\ell_s}W_0$, and add $w^{7/6}D^{\le\ell_s}W_0$ in supremum.
2. In the frame and connection use the norms of (9), now with comparison to the unrotated unshifted compactified model $R_*=1-u\Omega$. Include $M_{k_s}$ and lower suprema of the differences of $s_i,\mu,\operatorname{tr}T$, and of $w^{d_0}\widehat T$. Equivalently the regular coefficients are $b,a/u,E,c/u$, the screen rotations $P_{Xij}$, $s_i,\mu,l_{ij},w^{-3/4}l_{Li}$ and the incoming trace, with their model values removed. The incoming shear $n=-2\Omega T$ costs at most the $T$ weight. Include $S_{k_s}$ of one extra angular derivative of the differences of $T,l$ and $M_{k_s}$ of one extra angular derivative of $\operatorname{tr}T,\widehat l$. Include $H^{k_s+1}_{x,\omega}$ of $f,z$ and $H^{k_s}_{x,\omega}$ of $J$ in GC-012 (6) on the front.
3. Include regularity of the optical chart and propagated null graph. At fixed $x$ the angular metric is uniformly comparable to the model if the frame bounds hold. The shift of the graph and the Jacobian of its angular generator flow are close to their initial values by the $f$ bound and the integral of $\|\partial_\omega b\|_\infty$ over the fixed interval. These strict margins follow initially from the old overlap. Take all departure bounds on that overlap at $O(\varepsilon)$.

Use $Q=T(m,m)$ and $\mathcal P=-C_{\bar m}Q$. From GC-012,
\[
 NQ=W_0+2\Omega(\operatorname{tr}T)Q,\qquad
 -C_{\bar m} W_0=N\mathcal P+(NC_{\bar m})Q
                       +2\Omega C_{\bar m}(\operatorname{tr}T)Q.      \tag{S4}
\]
In particular the incoming shear in this correction is divided by its known factor $\Omega$ **through the regular unknown $T$**, with no estimate dividing a bound by $\Omega$. The symmetric trace-free equation for $l$ contains $2\widehat T$ and the trace-free symmetric part of $-nl$, so $NC_{\bar m}$ has zero model value and at most one singular factor. The correction already satisfies
\[
 M_{k_s}(w^{d_0}\mathcal P)+S_{k_s}(w^{-1/4}\mathcal P)
  +S_{k_s}(\partial_\omega\mathcal P)+S_{k_s}(uN\mathcal P)
       \le C B^2 .                                                \tag{S5}
\]
For the angular product put one extra derivative on either $\widehat l$ in $M_{k_s}$ or $\widehat T$ in $S_{k_s}$. When it is the lower derivative factor use the corresponding undifferentiated norm with the derivative reserve. In the last product use (S4) and $u W_0$ in weighted curvature control. A high regular coefficient may meet $u W_0$ of lower order using its mixed norm. The integrability conditions are $4d_0<1,\ 2d_0+1/2<1$.

