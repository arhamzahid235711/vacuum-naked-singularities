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

