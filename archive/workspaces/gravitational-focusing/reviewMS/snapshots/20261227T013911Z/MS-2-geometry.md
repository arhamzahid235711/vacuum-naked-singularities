# MS-2e–g. Recovering the geometry on an incoming annulus

**Status.** Work on the a priori estimates. The initial inputs, gauge construction and continuation are separate issues. These notes propose to close (9)–(10) of MS-2d without a high ordinary derivative across $u=0$. All constants are for fixed $k\ge12$ and fixed shell ratios. Write $e>0$ for the size of the bounded curvature fluxes and outer data. Write $B=e^{3/4}$ for the bootstrap size of all other weak norms. With this convention any $O(B^2)$ is $o(e)$ and an $O(B^3)$ error in a squared norm is $o(e^2)$. The discussion does not apply to arbitrary smooth metrics with small angular conformal perturbations.

## MS-2e. Exact parallel transport identities

Work in the frame of MS-2a. Use real screen indices $i,j=1,2$. Write
\[
 \nabla_XN=h_X N+n_{Xi}e_i,\quad
 \nabla_XL=-h_X L+l_{Xi}e_i,\quad
 \nabla_X e_i=\tfrac12 l_{Xi}N+\tfrac12 n_{Xi}L+P_{Xij} e_j.
                                                               \tag{G1}
\]
Here $P_{Xij}$ is a skew connection, different from the scalar correction $P$ of MS-2a. Use $h_i=h_{e_i}$, $\kappa=-h_L$. The gradient property gives $n_{Li}=-2h_i$. If $\Gamma_{XYZ}=g(\nabla_X Y,Z)$ with $X,Y,Z$ frame vectors, then
\[
 N\Gamma_{XYZ}=R_{ZY N X}-n_{Xi}\Gamma_{e_iYZ},\qquad
 N X^\mu=-h_X\delta^\mu_u-n_{Xi}e_i^\mu.                       \tag{G2}
\]
Indeed the commutator $[N,X]=-\nabla_X N$ and parallel propagation along $N$ prove both formulas. The equation for $n$ is $Nn=-n^2-R_{\cdot N\cdot N}$, so $N\operatorname{tr}n=-|n|^2$. Precisely the trace-free part of this equation involves $W_0$. In (G2), $Nh_i,N P_{e_i jk}$ use at worst $W_1$, $N h_L,N P_{Lij},N l_{ij}$ use $W_2$, and $N l_{Li}$ uses $W_3$. In particular
\[
 N\widehat l=-\mathrm{tf}\,\mathrm{sym}(n l),\qquad
 N h_L=-\tfrac12 R_{L N N L}+2|h|^2,                           \tag{G3}
\]
where the hat on $l$ means the symmetric trace-free part. The first equality uses the vanishing of the symmetric trace-free part of $R_{i L N j}$, as in (3) of MS-2a.

Write $\mathcal D$ for the projected screen connection, also when its planes are nonintegrable. For $Q=n,l$, respectively $Y=N,L$ and $\varsigma=1,-1$, the Codazzi relation is
\[
 \mathcal D_i Q_{jk}-\mathcal D_j Q_{ik}
   +\varsigma (h_j Q_{ik}-h_i Q_{jk})=R_{kYij}.                 \tag{G4}
\]
To verify this, insert (G1) into the curvature commutator. The screen part of $[e_i,e_j]$ is absorbed by $\mathcal D$, its $L$ component is zero by $n_{ij}=n_{ji}$, and its $N$ component differentiates a parallel vector. In particular no derivative of a vertical twist is omitted.

On $u=0$ the screen is tangent to the cuts and $l$ is symmetric. There $l_{Li}=0$ and
\[
 \begin{split}
 \mathcal D_L l&=\kappa l-l^2-R_{\cdot L\cdot L},\\
 \mathcal D_L h_i&=-e_i\kappa-2l_{ij}h_j-\tfrac12 R_{L N L i}.
 \end{split}                                                    \tag{G5}
\]
For the second formula differentiate $-g(\nabla_{e_i}N,L)/2$ along $L$. The commutator is $[L,e_i]=P_{Lij}e_j-l_{ij}e_j$, because $n_{Li}/2=-h_i$. The derivative of $\nabla_L N=-\kappa N-2h_j e_j$ contributes $-e_i\kappa-\kappa h_i-l_{ij}h_j$ and the derivative of $L$ in the pairing contributes $\kappa h_i$. This proves the second formula after subtracting the screen rotation. The same bracket and $\nabla_L L=\kappa L$ give the first.

For $\theta=\operatorname{tr}l$ let
\[
 H_i=e_i\theta+\theta h_i .
\]
Taking the trace of (G5), using $\mathcal D_Ld\theta=dL\theta-l\,d\theta$ and substituting the second equation gives the exact identity
\[
 \mathcal D_L H=(\kappa-\theta)H-lH-d|\widehat l|^2
           -\theta\widehat l\,h-|\widehat l|^2h
           -\tfrac12\theta R_{L N L\,\cdot}.                    \tag{G6}
\]
Thus the apparent extra angular derivative of $\kappa$ cancels. The linear coefficient of $H$ on a flat unit-speed cone is $-3/v$, whereas $H$ scales as an inverse length squared. Both (G5) for the variation of $l$ itself and (G6) have a strictly damped leading equation after rescaling.


## MS-2f. Spacelike outer boundary and the choice of frame

The following comparison keeps the order-one flat terms in the transport equations. Ignoring the change of origin in these terms gives an incorrect smallness argument.

Use a spacelike outer face $t_{\rm init}=0$, with initial Cartesian radius $2v$ and usual angular labels. Assume that, in each shell after scaling, the data have a classical vacuum collar $|t_{\rm init}|<c v$ which is $O(e)$ from flat in $C^{k+5}$ with $c>0$ fixed. The assumptions can also start with an optical $v$ agreeing with $|x|/2$ on the spatial face and $N$ future. The inward affine coordinate $y$ has $y=-v$ on the face, $Ny=1$. Transport angular labels along $N$. In the collar these coordinates, the screen frame $e_i^0$ taken initially tangent to the cuts and parallel along $N$, and the paired $L^0$ are close to their flat counterparts in $C^{k+2}$. Indeed the null normal is recovered by the gradient and null conditions from $dv$ restricted to the spatial tangent space. The normal flow, its parallel transport and the inverse map have these estimates by differentiating the ODEs, with the model Jacobian bounded below.

Let $f(v,\omega)$ be the value of $y$ on the outgoing front. Put $u=y-f$ and extend the front frame by parallel transport. There is a real vector $z=z(v,\omega)$ with
\[
 e_i=e_i^0+z_i N,\qquad L=L^0+2z_i e_i^0+|z|^2N.                 \tag{G7}
\]
The frame on the front is taken with this screen orientation. Write $R=v-u-f$, $R_f=v-f$ and use $\mathring e_i$ for a unit-sphere frame. The flat comparison uses the same $f,z$, with no eikonal restriction on them:
\[
 \begin{split}
 E_i^0&=R^{-1}\mathring e_i,\qquad
 c_i^0=z_i-R^{-1}\mathring e_i f,\qquad
 b^0=2z_i R^{-1}\mathring e_i,\\
 a^0&=|z|^2-\partial_v f-2z_iR^{-1}\mathring e_i f,\\
 n^0&=-R^{-1}I,\qquad h_i^0=z_i/R,\quad
 h_L^0=2|z|^2/R .
 \end{split}                                                     \tag{G8}
\]
Here $E_i,c_i$ are the real screen components of MS-2a. Indeed before rotation $\nabla_{e_i^0}N=-e_i^0/R$ in flat space. The angular spin connection and the other screen rotation coefficients are obtained by (G7) without differentiating $z$: a derivative of $z$ there multiplies a normal orthogonal to the rotated screen. The same is true for all coefficients of $N$. Thus for these coefficients and the displayed coordinate components, the actual values at $y=-v$ differ from (G8) by $O(e)$ through order $k$ on the shell if $f$ is bounded through $k+1$ and $z$ through $k$ in Sobolev norms. The formula also holds on fixed interior cuts of the original collar with $R$ as given. In taking traces of conormal derivatives in that collar differentiate (G7) with $u=y-f$ before evaluation. The assumed collar bounds supply all the normal derivatives required.

Here and in MS-2g let $S_k$ denote the sum of spacetime $L^2$ norms of conormal derivatives through order $k$, and $M_k$ the corresponding sum in $L^2_vL^\infty_u L^2_\omega$. Take comparable shells $[v_*,2v_*]$ rescaled by $v_*$, covering an interval starting at a small positive $v_{\rm in}$. The equations are used between a fixed ratio outer cut in the known collar (with $u$ near $-v$) and $u/v=1/3$, always on full spheres. The estimates of MS-2d extend on the outside to $u/v$ near $-1$, because (6) is unmodified there, $t$ is replaced by $v$ in the damping argument, all the weights there are bounded above and below, and the polar commutations still span conormal derivatives. Physical lengths, curvatures and connection coefficients in all norm statements are expressed in shell units.

**Geometric recovery claim.** Assume (7) at size $e$ and the trace estimates
\[
 \|W_3|_0\|_{H^k(v,\omega)}+\|W_4|_0\|_{H^k(v,\omega)}\lesssim e       \tag{G9}
\]
on every rescaled shell. Assume at size $B$ the bounds (8)–(9), the full $H^{k+1}(v,\omega)$ bounds on $f,z$, the scaled $S_k$ bounds on $\partial_\theta(n+I/r),\partial_\theta(l-I/r)$ with $r=v-u$, and $M_k$ on $\partial_\theta\operatorname{tr}(n+I/r)$ and $\partial_\theta\widehat l$. Assume also the $H^k(v,\omega)$ bound at size $B$ for $H$ on $u=0$. Near $v_{\rm in}$ take all deviations, in the indicated norms as well as their initial angular norms on the first cut, of size $O(e)$. These are a priori hypotheses. Then the geometric bounds just listed, apart from the curvature estimate (8), can be improved to $O(e)$, and (10) holds with right-hand side $O(B^2)$ already at bootstrap size. No assumption on $N W_0$ without a weight is needed.

We use the following norm rules in proving the claim. On a rescaled shell all $S_k$ or $M_k$ product estimates below assign the $L^2$ derivatives to a factor of highest order and pointwise bounds to the others. A factor bounded in $M_k$ controls lower derivatives in $L^\infty$ by the one-dimensional $v$ Sobolev estimate and two angular derivatives. This is applied at fixed $s=u/v$, so the derivative in $v$ is $\partial_v+s\partial_u$. Explicitly $\sup_{v,s}\|G(v,s)\|_{H^2_\theta}\lesssim\sum_{j=0}^1\|\partial_v^j|_s G\|_{L^2_vL^\infty_s H^2_\theta}$, with the analogous one-sided estimate on uniformly sized overlapping intervals. Low derivatives of an angular derivative with only $S_k$ control can instead be estimated from (9) for the undifferentiated factor. A product of two singular factors bounded in $M_k$ after the weight $w^d$ is $S_k$ bounded because $4d<1$. A product of a top angular derivative only in $S_k$ with a lower singular factor is bounded in $L^2_v L^1_u L^2_\theta$ by $2d<1$. This is used for integrated equations. All these rules apply on a segment of a final shell by restriction when the suprema are among the bootstrap assumptions or by using the preceding overlapping interval.

### Step 1. Recovering the singular incoming shape

A subscript $\Delta$ in this step means subtraction of the **tilted** reference (G8). Fix $v$ and integrate (G2) from the outer collar. From the traced equation and cancellation of its flat part,
\[
 N(\operatorname{tr} n)_\Delta
   =2R^{-1}(\operatorname{tr} n)_\Delta-|n_\Delta|^2 .
\]
It follows that $M_k((\operatorname{tr}n)_\Delta)+M_k(\partial_\theta(\operatorname{tr}n)_\Delta)=O(e)$. Indeed differentiate the integral equation and use the preceding $L^1_u$ estimates on the quadratic terms. The differentiated coefficient $2/R$ is bounded in shell units including the derivatives of $f$. Its nonconstant angular derivatives are $O(B)$ in $H^k$, paired with an $O(B)$ deviation. Terms from the lower integration limit are collar terms. Equivalently for $u\partial_u$ derivatives use $N u\partial_u=u\partial_u N+N$ and induction. The linear coefficient is bounded on an interval of bounded length so the integral inequality costs only a fixed Gronwall factor.

Likewise $M_k((h_i)_\Delta)+M_k((c_i)_\Delta)=O(e)$. For $h_i$ the curvature source in (G2) has size $O(e)$ in $S_k$. The $n_\Delta h$ product costs $O(B^2)$ in $S_k$ because the comparison $h_i^0$ itself is $O(B)$. The equation for $c$ has the terms $-h_i-n_{ij}c_j$, with $c^0=O(B)$ before division by $u$, giving the same estimate. Here the integration of $D^I W_h$ at fixed $v$ means the $L^2_\theta$ Cauchy–Schwarz estimate in $u$ followed by $L^2_v$. Integrals are not estimated by absolute integrals of $W_0$ through zero.

Use the $n$ equation (G4), contracted in the first and third screen indices. After subtracting the tilted flat equation it gives, on the round sphere for each fixed $(u,v)$,
\[
 \operatorname{div}_{q}\widehat n
      = O_{S_k}(e) .                                             \tag{G10}
\]
Here tensor components are identified by the abstract round frames and $O_{S_k}$ means an expression bounded in that norm. To check the count, the connection on the isotropic part differentiates only the trace. In $e_i(\operatorname{tr}n)$ the angular derivative is already controlled. For $c_iN(\operatorname{tr}n)_\Delta$ use the trace ODE, and for $(c_i)_\Delta N\operatorname{tr}n^0$ use the preceding $M_k$ bound. The angular frame error acting on $\operatorname{tr}n^0$ gains the small factor $d_\theta f$. In the remaining terms a connection error or angular frame error multiplying $\widehat n$ or an angular derivative of it costs $O(B^2)$ in $S_k$. For the transverse error $c_iN\widehat n$ use $c_i/u$ from (9), $Nn$ from (G2) and $uW_0$ from (7)–(8). The terms $h n-h^0 n^0$ are $O_{S_k}(e)$ by the bounds for $h$. The curvature on the right of (G4) has index one. The remaining principal angular operator on $\widehat n$ is $(v-u)^{-1}\operatorname{div}_q$, proving (G10).

The round trace-free divergence controls one full derivative. In fact for a symmetric trace-free tensor $U$ integration of the curvature commutator gives
$2\|\operatorname{div}_q U\|_2^2=\|\nabla_q U\|_2^2+2\|U\|_2^2$ on the unit sphere. One may verify the local principal identity at a normal frame by writing $U_{22}=-U_{11}$, then integrating the two cross terms by parts and commuting their derivatives. Higher orders follow by commuting rotations, whose Lie derivatives span all angular derivatives up to bounded zeroth-order terms. Thus (G10) gives $S_k(n_\Delta)+S_k(\partial_\theta n_\Delta)=O(e)$.

To upgrade to $M_k(w^d n_\Delta)$, the equation for $N n_\Delta$ gives $S_k(w^p N n_\Delta)=O(e)$, using (7) and the product rule with $4d<1$. Apply the half-interval primitive estimate of MS-2b to each conormal derivative, using a starting value averaged over a fixed subinterval separated from zero on its **own side**. This value costs the $S_k$ norm just obtained by angular inversion. The commutator with $N$ costs only a multiple of a lower $N$ derivative. This proves the weighted $M_k$ estimate on both sides.


### Step 2. The front and the tilt

For $E,b,P_{e_i jk},P_{Lij},h_L$ subtract the tilted equations (G2). The curvature sources are $W_1,W_2$ or absent. All coefficients on the right normalized by this subtraction are already $M_k$ bounded by $O(e)$ or $M_k$ bounded with weight $w^d$ in the case of $n_\Delta$. The background screen rotation is generally nonzero, so its product with $n_\Delta$ requires precisely the bound from Step 1. The initial collar values have the needed estimates by (G7)–(G8). The integral inequality as in Step 1 gives $O(e)$ for the $M_k$ differences. In particular $M_k(\kappa)=O(e)$ since the tilted $h_L^0$ is quadratic in $z$. For $a$ the same conclusion on the **difference** uses $N a=-h_L-n_{Li}c_i$. At $u=0$ use $a=c=0$ in (G8) to deduce
\[
 \|\partial_v f\|_{H^k(v,\omega)}
       +\|z_i-R_f^{-1}\mathring e_i f\|_{H^k(v,\omega)}=O(e)         \tag{G11}
\]
in rescaled units. Quadratic terms in $D f,z$ here cost $O(B^2)$. These are tangential derivatives of the trace fields; they follow from $M_k$ for smooth fields by evaluation at zero for $D=\partial_v,\partial_\theta$. Integrating the first estimate gives $f=O(e)$ in scaled $H^k$. More explicitly, on each $v\in[R,2R]$ the $H^k_\omega$ norm of the increment is at most $CRe$ by Cauchy–Schwarz. The geometric sum over the earlier shells is at most $C'Re$. The derivatives containing $\partial_v$ follow directly. We now know $z$ to order $k-1$ at size $O(e)$.

Set $U=l-v^{-1}I$ on the front. Equations (G5)–(G6) imply
\[
 (\partial_v+b^A\partial_A)U+2U/v=F,\qquad
 (\partial_v+b^A\partial_A)H+3H/v=G,
\]
where on each shell $\|F\|_{H^k}+\|G\|_{H^k}=O(e)$ in shell units. Indeed the linear inhomogeneities are $\kappa I/v$ and the displayed curvature terms, bounded by (G9) and Step 2. The rotation terms involve $P_L$ multiplying $U,H$ (the identity is invariant) and are quadratic at bootstrap size. The only top derivative not directly in (9) in the nonlinearities is from $d|\widehat l|^2$ in (G6), which is controlled by the bootstrap $M_k$ of $\partial_\theta\widehat l$ and has a second small factor. No derivative of $h_L$ beyond order $k$ is used.

Integrate these two damped equations. For clarity, commute angular derivatives through $k$ in a fixed round atlas, combine them by a partition and take the spherical $L^2$ pairing. The leading $b\partial_\theta$ term costs $\|\partial_\theta b,b\|_\infty$ times the squared norm by integration by parts. The commutator costs $C\|b\|_{H^k_\omega}$ times the squared norm by the derivative product rule, placing angular derivatives through $\lfloor k/2\rfloor+1$ in $L^\infty$. Frame transitions cost this same bound. In physical units $\int_R^{2R}\|b\|_{H^k_\omega}dv=O(B)$. Therefore on a complete doubled interval the scaled norms $v\|U\|_{H^k_\omega},v^2\|H\|_{H^k_\omega}$ obey a recurrence with factor $2^{-1}\exp(C B)$ and source $C e$. Indeed the two integrating factors are $v^2$ and $v^3$, while the inhomogeneities have sizes $O(e/R^2)$ and $O(e/R^3)$ in the shell root-mean-square norm. The recurrence contracts and gives $O(e)$ on all shells and their partial final intervals. The mixed $v$ derivatives through $k$ follow by solving the two equations for $\partial_v U,\partial_v H$ and inducting in the number of $v$ derivatives. Each use adds only one angular derivative of a lower-$v$ unknown at the same total order, with a bounded coefficient. Products differentiating $b$ have the already assumed two small factors. Thus both scaled $H^k(v,\omega)$ estimates hold.

Next $N l=R_{\cdot L N\cdot}-nl$ with the curvature term as in (G2). Since $R_f/R$ is the integrating factor for transport of the flat initial value, Step 1 implies
\[
 M_k\big(l-(R_f/(v R))I\big)=O(e).
\]
In fact the derivatives of this displayed comparison solve $N l^0=R^{-1}l^0$ starting from $I/v$, and the forcing in the difference is $W_2-n_\Delta l$, controlled in $S_k$. In particular $M_k(l-I/(v-u))=O(e)$ by the estimate for $f$. The corresponding $l_{Li}$ is zero at $u=0$, and satisfies an equation with a $W_3$ source and $2h_j l_{ji}$. For the moment these give a bound at size $B$ with weight $w^{-(1+b_*)/2}$ by Cauchy–Schwarz from the front, since
\[
 \left|\int_0^u W_3(s)\,ds\right|
 \le C |u|^{(1+b_*)/2}\|w^{-b_*/2} W_3\|_{L^2_u}.
\]
For conormal derivatives of this primitive differentiate after setting $s=u\tau$ inside the integral. Thus no trace of a high derivative in the transverse variable is required.

To finish the $z$ estimate, evaluate $l$ on the outer collar. For tangent angular vectors on the original spatial cut,
\[
 l_{ij}\big|_{\rm init}
       =(2v)^{-1}\delta_{ij}
          +2 (2v)^{-1}\mathring e_i z_j
          +2(2v)^{-1} \mathring P_{ikj} z_k
          +O_{H^k}(e+B^2),                                       \tag{G12}
\]
where $\mathring P_{ikj}=q(\nabla_{\mathring e_i}\mathring e_k,\mathring e_j)$.
For this formula use $\nabla_NL=0$ to replace the derivative direction by $e_i^0$ on the cut and differentiate (G7). The derivative of $2z_j$ gives the second term, and the leading spherical connection the third. The component paired with $z_j N$ has no order-one background since $g(\nabla_{e_i^0}L^0,N)=0$ in flat space. Other terms have a collar error or a pair of $z$ factors. The $H^k$ trace of $l$ on this nonconstant cut is controlled by the above $M_k$ estimate and the collar: derivatives tangent to the cut can be written using $\partial_v,\partial_\theta$ plus bounded multiples of $\partial_u$. For the terms evaluating a normal derivative at $u=-v-f$, use (G2) and the known curvature and normal jets in the initial collar. They contain strictly fewer derivatives of the initial $l$ and at most $k$ derivatives of $f,z$. Induction gives the corresponding $H^k$ trace estimate. Equivalently integrate the $l$ equation to the variable endpoint and differentiate the resulting integral including its endpoint terms.

Equation (G12) and the lower-order $z$ estimate bound every derivative of $z$ of order $k$ with at least one angular derivative by $O(e)$. The pure $v$ derivative through order $k$ follows from (G11) and the $H^k$ estimate of $\partial_v f$. Consequently $\|z\|_{H^k}=O(e)$ and (G11) gives $\|f\|_{H^{k+1}}=O(e)$. Substituting again into (G12) controls the order $k+1$ derivatives of $z$ with at least one angular derivative. The remaining pure $v$ derivative can be obtained from $l_{Li}$ on the outer cut: differentiate (G7) in the direction $L$ modified by a multiple of $N$ tangent to the initial hypersurface. This direction is $\partial_v+b^A\partial_A$ in initial surface coordinates and the coefficient of $\partial_v z_i$ is exactly two. Its other terms in flat coordinates are zero in the absence of $z$, and consist of connection terms linear or higher in $z$, plus $2b^A\partial_A z_i$. The latter has the angular derivative just estimated. The collar errors are $O(e)$ through $k$. Now $M_k(h_i)=O(e)$ from (G8) and Step 1, so the $l_{Li}$ estimate and its boundary trace improve to $O(e)$ by the same Cauchy–Schwarz estimate and endpoint differentiation. This proves the $H^{k+1}$ bound for $z$.

All comparisons in (G8) can now be replaced by the ordinary flat frame at $f=z=0$ at cost $O(e)$ in $M_k$. For $c_i/u$ and $a/u$ integrate $N c_i=-h_i-n_{ij}c_j$ and $Na=-h_L-n_{Li}c_i$ from zero. The first integrand is bounded in $M_k$ without a singular weight because $c_j/u$ is already bounded at bootstrap size, giving a spare factor $u$ multiplying $n_{ij}+I/(v-u)$. The same holds for $Na$. Division by $u$ just averages the integrand and preserves the stated conormal bounds. This proves all of (9) at the improved size, with lower-order pointwise bounds by the stated Sobolev rule.


### Step 3. The extra angular derivative of outgoing shear

On $u=0$ the $H^k$ bound for $H$ and $h$ controls $d\theta$ by (G6) and the definition of $H$. Contract (G4) for $l$ there. Since $c_i=0$, the round divergence estimate used in (G10), now with source $W_3$ and $d\theta$, gives the additional angular derivative of $\widehat l$ in $H^k(v,\omega)$ at $u=0$. The difference of angular operators costs $O(B^2)$ by (9) and the assumed extra derivative bound. A connection acts trivially on an isotropic identity.

Away from zero write $l=\widehat l+\frac12\theta I+\frac12\vartheta J$, where $J$ is the oriented antisymmetric matrix. Contracting (G4) in its first and third screen slots now gives a relation for the sum of a gradient of $\theta$ and, up to sign, a rotated gradient of $\vartheta$, with right side given by the divergence of $\widehat l$ and lower terms. On the unit sphere the gradient and rotated gradient ranges are orthogonal by integration by parts. Their squared norms thus add. Comparison with the round system gives
\[
 S_k(\partial_\theta\theta)+S_k(\partial_\theta\vartheta)
       \lesssim e+ S_k(\partial_\theta\widehat l).                  \tag{G13}
\]
Here $\partial_\theta$ denotes any angular coordinate derivative, with the variable $\theta$ in its argument denoting the trace. Use $R_{kLij}$ of index three in (G4). The $c_iN l$ terms use (G2) and $W_2$ in $S_k$. Angular comparison errors, with an actual derivative on the deviation, are $O(B^2)$ using the assumed $S_k$ bounds. Other terms use only the estimates already proved. Round rotations commute with the gradient system and its Hodge star, so this argument works after the conormal derivatives also.

To estimate the right side of (G13) first, apply an extra angular derivative to (G3) for $\widehat l$, then integrate in $u$ from zero. At linear order about flat space the only terms with that derivative are $(v-u)^{-1}\partial_\theta\widehat l$ and $-(v-u)^{-1}\partial_\theta\widehat n$. There is no derivative of $\theta,\vartheta$ at linear order because symmetric trace-free projection kills the isotropic and skew parts. Products of deviations with one extra angular derivative are bounded by $O(B^2)$ in $L^2_v L^1_u L^2_\omega$ by the stated product rules. Thus the integrating factor for the first term and the bound on $\partial_\theta\widehat n$ give $M_k(\partial_\theta\widehat l)=O(e)$. Differentiating the integral equation causes no extra initial term for $u\partial_u$. Alternatively use the commutator in Step 1. Now (G13) proves the full $S_k$ estimate.

Finally $P=C_{\bar m}B_m$ has
\[
 S_k(\partial_\theta P)+S_k(u N P)\lesssim B^2                 \tag{G14}
\]
even **before** the improvement, given the bootstrap bounds. For $\partial_\theta C_{\bar m}$ use $M_k(\partial_\theta\widehat l)$ and for $\partial_\theta B_m$ use $S_k(\partial_\theta\widehat n)$. When the latter is low use $M_k(w^d\widehat n)$ with the additional available derivative count. The $uN$ estimate uses (2)–(3) of MS-2a and $uW_0$ bounded by (7) or (8). The two factors vanish in the flat comparison. The quadratic terms containing a singular coefficient use $4d<1$. This gives (10). $\square$

## MS-2g. Lower curvature estimates and trace inputs

In this same smooth a priori setting, (7) implies (8) up to a fixed factor on full overlapping rescaled shells if the geometric bootstrap assumptions hold. For $W_0$ use $v$ and spherical Sobolev in the Hilbert norm with $u/v$ fixed. More precisely angular Sobolev on each slice gives the $L^2_u L^\infty_\theta$ estimate from two angular derivatives in $L^2$, followed by one $v$ derivative at fixed ratio to take the supremum. Dyadic one-dimensional Sobolev on $w\simeq 2^{-j}$ at one extra $u\partial_u$ derivative also gives
\[
 \sup w^{p+1/2}|D^I W_0|\lesssim e \qquad (|I|\le l+1).
\]
The margin in $k$ suffices for these applications. Alternatively (8) for $W_0$ alone follows from the $v$ flux and angular Sobolev on each $v$ separately. For $W_1$, solve (G4) for $R_{kNij}$ using Step 1, which controls $n$ and its lower angular derivatives with weight $w^d$. The term $c_i N n$ costs at most $C B w |W_0|+O(e w^{-d})$ after subtracting the flat terms. Since $p-1/2=d$, this gives (8) for $W_1$. The two components of $R_{kN12}$ determine $W_1$ by the spin decomposition. One can also use the $N W_1$ equation on each half interval, starting at a value averaged away from zero as in Step 1. These bounds use no improved estimate for $W_1$ in proving Step 1 except its $S_k$ bound.

For $W_2$ apply the second equation of (1) at $h=1$ after subtracting $NP$ in (2). The differentiated right side through $l$ is integrable on the radial interval. Indeed the angular and $uN$ derivatives of $W_1$ use the $S_k$ estimates and a $v$ and two angular Sobolev derivatives. Coefficients multiplying $W_2$ grow at worst as $1+B w^{-d}$, so a single application of Cauchy–Schwarz in $u$ costs the already controlled $S_k$ norm uniformly in $v,\omega$ at these lower orders. The residual products in (2)–(3) are integrable because $2d<1$. Initial values in the smooth outer collar are $O(e)$. For conormal derivatives the commutator with $N$ uses the same source estimate at strictly lower order. This bounds $W_2-P$ without a singular weight at low order. The product $P$ is bounded at that order with $w^d$ by (9). For $W_3,W_4$ the second equations of (1) at $h=2,3$ have the exact form of an angular derivative of the preceding curvature plus three connection products from $T_{\bar m,h}$. The terms involve only components of index at least one, their conormal derivatives in $S_k$, and coefficients at worst $1+B w^{-d}$. The same integral estimate gives the desired pointwise bounds, even without the $w^d$ loss for these two. Angular and $v$ Sobolev for this step use at most $l+1+2+1\le k$ derivatives. These estimates are applied on complete spheres and a fixed rescaled interval, including across the front; all the absolute integrals used are finite under the stated weights.

To obtain (G9) from the outgoing boundary term in (11), use $W_4,W_3$ only. For smooth fields the lifted commutations of $Y_4^I$ at $u=0$ have only lower terms of index four. Those of $Y_3^I$ have lower terms with indices three or four. This follows by the filtration of MS-2c, since an increase of index carries a factor of $u$ and vector fields are tangent to the front. The restrictions of the commutators span the angular and $v$ derivatives there. Induction on the order gives (G9) from that flux. No estimate on the uncorrected $W_2$ trace is required.

