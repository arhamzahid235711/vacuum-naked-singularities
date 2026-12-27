# MS-2d. Conditional nonlinear shell inequality

**Status.** A priori estimate on a smooth annulus, with specified assumptions on the frame. This lemma is meant to isolate the geometric estimates needed to close the argument. It is not yet an existence result. Uses MS-2a–c. The cutoffs and constants in this note are independent of the thickness of any regularization of the front.

Use the notation of MS-2-current. By a constant dilation work on
$1\le v\le2$, $-1/3\le s=u/v\le1/3$, possibly truncated by outgoing or spacelike boundaries. Assume comparison of volume density with the model up to a factor two. Set $w=|s|$, $p=2/3$, $d=1/6$, $b_*=1/2$. Write $D$ for words in $\partial_v,u\partial_u,\partial_\theta$ on the usual finite sphere charts. Use a finite family of nested charts with fixed smooth dyads, summing component norms on smaller patches. Take $k\ge12$ and $l=\lfloor k/2\rfloor+1$. All appearances of $O(e)$ below have constants fixed as $e\to0$. The index $m$ of the complex screen vector is not a derivative count.

Suppose the curvature norms through $k$ obey
\[
 \sum_{|I|\le k}
 \Big(\|w^p D^I W_0\|_2+\|D^I W_1\|_2+
         \sum_{h=2}^4\|w^{-b_*/2}D^I W_h\|_2\Big)\le e,             \tag{7}
\]
where norms without subscripts for a variable integrate on the whole slab. Through $l$ also assume
\[
 \|w^p D^I W_0\|_{L^\infty_v L^2_u L^\infty_\theta}
  +\sum_{h=1}^4\|w^d D^I W_h\|_\infty\le e.                          \tag{8}
\]
A sum bounded by a fixed multiple of $e$ is equivalent for this lemma.

Let $\Gamma$ denote the differences from flat polar frame values of
\[
 b,\ a/u,\ E,\ c/u,\ A_X,\ B_L,\ C_m,\ C_{\bar m},\
   w^{-(1+b_*)/2}C_L ,
\]
where $X=L,m,\bar m$ in the spin coefficients. Use the analogous notation $\Gamma_-$ for $B_m,B_{\bar m}+1/r$. Assume that for $G=\Gamma,w^d\Gamma_-$,
\[
 \sum_{|I|\le k}\|D^I G\|_{L^2_v L^\infty_u L^2_\theta}
       +\sum_{|I|\le l}\|D^I G\|_\infty\le e .                       \tag{9}
\]
For the two products defining the correction impose the additional bound
\[
 \sum_{|I|\le k}
 \left(\|D^I(\partial_\theta P)\|_2+
             \|D^I(uNP)\|_2\right)\le C e^2,\qquad P=C_{\bar m} B_m . \tag{10}
\]
No $(k+1)$st ordinary time derivative of the optical fields is assumed here. The pair correction requires precisely (10) and (9).

There exists a locally defined real future current $\mathcal J$ on this annulus such that, with the flat Lie commutations of MS-2c and $Y^I=\mathcal Z^I W$,
\[
 \mathcal J v\asymp v\sum_{|I|\le k}
       \big(w^{2p}|Y^I_0|^2+\sum_{h=1}^3|Y^I_h|^2\big),
 \qquad
 \mathcal J u|_{u=0}\gtrsim v\sum_{|I|\le k}\sum_{h=2}^4|Y^I_h|^2
       -C v\sum_I |P_I P|^2.                                     \tag{11}
\]
For the second assertion one uses boundary values, so the right side can instead be kept in the corrected variables, as below. There is an absolute $c_*>0$ such that on every subregion $D_0$ of the annulus,
\[
 \int_{D_0}\operatorname{div}_g\mathcal J\,d\mathrm{vol}_g
 \le -c_*\sum_{|I|\le k}\int_{D_0}
    \left(w^{2p}|Y^I_0|^2+|Y^I_1|^2+
        w^{-b_*}\sum_{h=2}^4|Y^I_h|^2\right)\,d\mathrm{vol}_g
          +C e^3 .                                                 \tag{12}
\]
The expression $P_I P$ denotes the commutation in MS-2c. On $u=0$ the lower bound in (11) with $|Y_2^I|^2$ replaced by $|Y_2^I-P_I P|^2$ holds with no subtraction term. The uncorrected trace of $P$ on the front is not controlled by (9).

### Proof, error ledger

First, (7) and the filtration of MS-2c give the same weighted $L^2$ estimates for $Y^I$. Indeed leakage from $W_0$ to component $h$ costs $w^h$ by the triangular rule on each spin argument. Leakage from $W_1$ into $h\ge2$ costs $w^{h-1}$. The same statements hold on the curvature side inverting the commutations, using the generating set in MS-2c, with constants depending on $k$. By (9), $P_I P$ and all lower-order such products have $L^2_v L^\infty_u L^2_\theta$ norm $O(e^2)$ after multiplication by $w^d$. In particular their $L^2$ norm with weight $w^{-b_*/2}$ is $O(e^2)$, since $2d+b_*<1$. Equation (10) gives $\|m(P_I P)\|_2=O(e^2)$, using (9) at order zero, the smooth fixed coefficients of $P_I$ and $m=E\partial_\theta+(c/u)uN$.

Write the equations for $Y^I$ with physical first-order operators and the flat zeroth-order coefficients at the given $(u,v,\theta)$. In pair one use the second entry $Y^I_2-P_I P$ in both the principal and zeroth-order terms. The resulting errors in pair zero have $L^2$ norm $O(e^2)$ with weight $w^p$. Those in all other pairs have unweighted $L^2$ norm $O(e^2)$. We detail the count.

* All terms from commutation of the difference in principal part are products of a conormal derivative of a coefficient from $\Gamma$ with a conormal derivative of curvature, with total derivative count at most $k+1$ and neither count above $k$. At least one is at most $l$. When the coefficient is low use (9) with (7). When high use (9) and (8), placing $L^2_\theta$ on the coefficient. The factor $w^p$ is provided in pair zero and in higher pairs any $W_0$ carries $O(w)$ by MS-2c. The bounds are $O(e^2)$.
* In the first rows of (1), coefficients of type $\Gamma_-$ occur only on $W_{h+2}$ and in the second rows only on $W_{h+1}$. In pair zero such products are harmless after multiplication by $w^p$. In the higher pairs the curvature index is at least two and $d\le b_*/2$ controls low $\Gamma_-$ times high curvature. High $\Gamma_-$ times low curvature is integrable in square because $4d<1$. A product with $W_0$ is confined to pair zero, except for $C_LW_0$ in the first row of pair one and $-C_{\bar m}W_0$ in the second row. The former uses $(1+b_*)/2>p$ in (9). All remaining unexceptional products follow by the same two placements. For components leaking out of pair zero include the $O(w)$ from the source filtration. In particular leakage of $\Gamma_-W_1$ requires no weighted curvature assumption on $W_1$.
* The exceptional second-row term is (2). After removing $NP$, (3) leaves only products bounded by the previous rules: a multiple of $B_m$ times one of $B_m,B_{\bar m}$ times a bounded outgoing coefficient, with at least two small factors including the trace-free factor in the background-zero expression $N C_{\bar m}$. For example a high singular coefficient times a low singular coefficient gives the weight $w^{-2d}$ in $L^2_u$. A high regular coefficient times two low singular ones satisfies the same bound. The last term of (2) satisfies the identical count. The remainder in MS-2c is controlled by (10), except for the allowed unweighted $NP$ leaking into pair zero. For that leakage the required weighted $L^2$ estimate follows directly from (2), (3), (7)–(9) through one lower order. The correction of the first row costs $m(P_I P)$ already bounded, and changing lower-order flat coefficients costs only undifferentiated $P_I P$.

Define the current by the sum of (4) with (6) in the physical frame, using $Y^I$ and the indicated correction only in pair one, multiplied by
\[
 v^{-1}H(s),\qquad H(s)=1-\lambda\,\operatorname{sgn}(s)|s|^{1-b_*},
\]
with sufficiently small constant $\lambda>0$. For global definition on each sphere use a partition of unity in the local frames if necessary. The lifted curvatures are polar components of the same abstract spinor, so their uncorrected currents agree on overlaps. If correction trivializations differ, derivatives of the partition cost only algebraic current differences, bounded in $L^1$ by $O(e^3)$ as above. Both parts of (11) follow from $Lv=N u=1$, $Nv=mv=0$, and $m u=L u=0$ at the cone. There is no $P_I P$ term in $\mathcal J v$.

In taking the divergence the first derivative terms are exactly those of the pairs. The errors just bounded are paired with weighted curvature and cost $O(e^3)$ by Cauchy–Schwarz. In the algebraic divergence terms one may replace the corrected entries by uncorrected entries at total cost $O(e^3)$. To check this, the flat coefficients are bounded and the singular multiplier derivative has weight $w^{-b_*}$ on the second entries only, paired with entries of index at least two in pair one. Its angular contribution has an extra factor $c=O(ew)$. In the remaining terms the errors from deviations in the connection are $O(e)$ times the quadratic form on the right of (12). Indeed $\mathrm{div}L$ and $\mathrm{div}m$ have bounded deviations by (9), since $\mathrm{div}L$ uses only the trace of $l$ and a normal acceleration coefficient, while $\mathrm{div}m$ uses the angular rotation and the $L,N$ coefficients, with the frame parallel along $N$. The deviation in $\mathrm{div}N$ is $O(e w^{-d})$ and multiplies $k_{h,*}|Y_{h+1}^I|^2$. Pair zero then has weight $w^{2p-d}$ and the higher pairs use $d<b_*$. Errors from applying the real frame instead of the flat frame to weights have the extra factor $O(ew)$ on a $u$ derivative. For a term involving $k_{0,*}$ this bounds $w|\partial_s k_{0,*}|$ by $C k_{0,*}$.

It remains to check the sign of the flat algebra. For each $Y^I$ the unmodified flat pair sum cancels identically, since (4) is a conformal current. This cancellation holds on arbitrary values of the fields after using the principal equations, or directly by the trace-free identity for the deformation term. Differentiating $v^{-1}$ produces the negative of the full $v$ flux divided by $v^2$. The change (6) costs at most $\frac23$ of that damping on its $D|Y_0^I|^2$ part, plus $C\mu$ times the full damping, exactly as in (5) with $v$ in place of $t$. Lastly $NH=-\lambda(1-b_*)w^{-b_*}/v$ gives the remaining coercive terms for $h+1\ge2$, and is favorable on the second entry of pair zero. $LH$ in the flat frame is bounded by $\lambda w^{1-b_*}/v$ and is absorbed by the $v$ damping for small $\lambda$. Choosing $\mu$ small first and then $\lambda$ gives (12). All the scalar weights used are continuous and have locally integrable weak derivatives. The pair calculation across zero is valid by separate integration on each half and cancellation of the boundary values for a smooth physical solution. $\square$

