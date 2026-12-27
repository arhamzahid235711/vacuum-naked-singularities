# MS-3 trace audit. A smaller sufficient set of matching traces

**Status.** Conditional consequence of the smooth one-sided vacuum hierarchy, with no individual trace assumption on $W_0,W_1,\widehat n$. Use MS-2a, MS-2e and the explicit conormal bounds through two orders in MS-3a on all scales. This argument works independently on either side. It can be applied to a piecewise classical reference once the stated bounds in the common marking are proved. It does not prove that the reference has those bounds.

## 1. Claim

Assume the two sides or two developments have the same limiting $E_i^A,b^A$ in the same $v,\omega$ marking and the same oriented screen trivializations. Convergence of their tangential derivatives follows under the displayed MS-3a bounds as described below. Assume all-scale smallness, in particular $v l$ close to $I$, $v\kappa$ small on the limiting front, and $h,\operatorname{tr}n=O(1/v)$ in physical units, uniformly as $v\downarrow0$. Then all the equalities (U1) of MS-3a follow. One can replace agreement of $E$ by agreement of the induced front metric if the limiting physical frames are aligned by the corresponding angular rotation. The front labeling and shift $b$ still have to match.

Throughout, write $L_0=\partial_v+b^A(0)\partial_A$, $\tau=\operatorname{tr}n$, $\theta=\operatorname{tr}l$, $r_i=l_{Li}$, and use the sign $h_i=-g(\nabla_{e_i}N,L)/2$ of (G1). In particular the outgoing normal torsion of Cz §2 is $-h$ on an integrable cut in this normalization.

## 2. Existence of the indicated one-sided traces

Work in any fixed rescaled shell with $w=|u|/v$. By (G2), all tangential derivatives through two orders of $E,b,h_i,h_L,P_{Xij},l_{ij},l_{Li},\tau$ have $N$ derivatives bounded by $C(1+w^{-1/3})$. For $\tau$ use $N\tau=-|n|^2$. For $r_i$ one has the stronger assumption $O(w^{3/4})$ on conormal derivatives through two orders. The quantities $c_i,a$ tend to zero with the factor $w$. By uniform integration on the appropriate half interval these fields have classical tangential limits at the front. For $W_2-P,W_3,W_4$ the first tangential derivative has the same integrable bound on its $N$ derivative by the corrected second-row system of MS-2a. The angular or $uN$ derivative in the source uses one extra conormal derivative, available by hypothesis. Thus these traces exist with one tangential derivative as well. This part establishes existence on each side, with no identification yet.

## 3. Rotate to the genuine cuts

The parallel frame is not generally tangent to the cuts away from the front. At a given sphere use
\[
 \tilde e_i=e_i-c_iN,\qquad
 \tilde L=L-2c_i e_i+|c|^2N .
\]
Then $\tilde e_i=E_i^A\partial_A$, $N$ is unchanged, $\tilde L$ is the paired normal, and the angular metric $\gamma$ is determined by $\gamma^{AB}=\sum_i E_i^A E_i^B$. Directly from (G1),
\[
 \begin{split}
 \tilde n&=n,\qquad \tilde h_i=h_i+n_{ij}c_j,\qquad
 \tilde P_{ijk}=P_{e_i jk}+c_k n_{ij}-c_j n_{ik},\\
 \tilde l_{ij}&=l_{ij}-2E_i^A\partial_A c_j-2c_kP_{e_i kj}
       -2c_j h_i-2c_jc_k n_{ik}+|c|^2n_{ij}.
 \end{split}
\]
In particular $\tilde l-l=O(w)$ while $\tilde h-h$ and $\tilde P_{ijk}-P_{e_i jk}$ are $O(w^{5/6})$, including one angular derivative. The limiting $l$ is symmetric since $\tilde l$ is. The limiting screen connection in the angular slots is the Levi-Civita connection of the limiting $\gamma$.

In the spin dyad this null rotation is $q\mapsto q-\bar c p$, $c=c_1+i c_2$. Thus $\tilde W_2=W_2-2\bar c W_1+\bar c^2 W_0$ and
\[
 \tilde W_2-W_2=O(w^{5/6}).
\]
This estimate is where the strict exponents of MS-3a are used. With the orientation of MS-2a, $W_2=\rho+i\sigma$ since $R_{NLNL}=4\Re W_2$ and $R_{m\bar m N L}=-4i\Im W_2$. Also $P=C_{\bar m}B_m=\tfrac12(\widehat l:\widehat n+i\widehat l\wedge\widehat n)$, where only the symmetric trace-free part of $l$ occurs. Consequently
\[
 W_2-P=-K_\gamma-\tfrac14\theta\tau+
                       i\operatorname{curl}_\gamma \tilde h +O(w^{5/6}).
                                                                    \tag{F1}
\]
Indeed use Gauss and curl on the rotated cuts, with $\tilde z=-\tilde h$, and the error in the shear product is $O(w)|\widehat n|$. This proves the desired trace formula without multiplying two independently undefined limiting fields.

## 4. Determining the outgoing and tangential coefficients

The exact angular bracket off the front is
\[
 [L,e_i]=\tfrac12 r_i N+(P_{Lij}-l_{ij})e_j.
\]
Its angular coefficients give in the limit
\[
 L_0 E_i^A-E_i^B\partial_B b^A=(P_{Lij}-l_{ij})E_j^A .
\]
The discarded terms $a N E_i^A$ and $c_i N b^A$ vanish by (G2). The symmetric and skew parts now determine $l$ and $P_L$ from the common traces, since $P_L$ is skew and the limiting $l$ is symmetric. The already identified angular connection supplies $P_{e_i}$.

In the off-front frame the outgoing Riccati formula extends to
\[
 \mathcal D_L l_{ij}=\kappa l_{ij}-l_{ik}l_{kj}
           -R_{iL jL}+\mathcal D_i r_j+h_i r_j.                  \tag{F2}
\]
To derive it, insert $\nabla_L L=\kappa L+r_i e_i$ in the curvature commutator for $\nabla_L\nabla_{e_i}L$, use the displayed bracket, and differentiate the last screen slot. The latter contributes $h_i r_j$ besides the screen rotation. The extra terms vanish as $w\to0$, since $r_j$ and its conormal derivatives are $O(w^{3/4})$ and $e_i=E_i^A\partial_A+(c_i/u)uN$. The $a Nl$ correction to $\mathcal D_L l$ also vanishes, as $N l=O(1+w^{-1/6})$. Taking the trace at the front gives
\[
               \kappa=(L_0\theta+|l|^2)/\theta .
\]
Here $\theta$ is bounded away from zero in scaled units. Thus $\kappa=-h_L$ is identified. The trace-free part of (F2) determines $W_4$.

## 5. Damped equations for $h,\tau$

Differentiating $-g(\nabla_{e_i}N,L)/2$ gives the off-front torsion equation
\[
 \mathcal D_L h_i=-e_i\kappa-2l_{ij}h_j-
                  \tfrac12R_{L N L i}-\tfrac12 n_{ij}r_j .
\]
Compared to (G5), the only additional term comes from pairing $\nabla_{e_i}N$ against the tangential part of $\nabla_L L$. It tends to zero even with the singular $n$. Vacuum Ricci contraction and (G4) give
\[
 -\tfrac12 R_{L N L i}
       =\sum_k R_{kLki}
       =\mathcal D_k l_{ik}-e_i\theta-\theta h_i+l_{ik}h_k .
\]
In the limit all normal-motion corrections in the derivatives vanish, including $c_i N\kappa$, $c_i Nl$ and $a Nh$. Hence on the common limiting front
\[
 \mathcal D_{L_0} h=\operatorname{div}l-d(\theta+\kappa)
                                  -(\theta I+l) h.             \tag{F3}
\]
The two sides therefore have difference obeying a homogeneous equation with symmetric damping at least $(3-C\epsilon)/v$ along the common generator. In physical units, integrating from any $v_0>0$,
\[
 |\delta h(v)|\le (v_0/v)^{3-C\epsilon}
                          \sup_\omega|\delta h(v_0,\omega)|
              \le C(v_0/v)^{3-C\epsilon}/v_0 .
\]
The angular generator ODE is smooth on every closed positive interval of $v$. No regularity of its flow as $v_0\downarrow0$ is needed for this supremum argument. Letting $v_0$ tend to zero proves equality. Now (G4) for $l$, with all normal-motion corrections tending to zero, determines the limiting $R_{kLij}$, hence the complex $W_3$.

Finally direct differentiation of $n_{ij}$ along $L$ and contraction gives
\[
 L\tau=2\rho-\kappa\tau-2\mathcal D^i h_i
                                     -l:n+2|h|^2 .             \tag{F4}
\]
For the curvature trace use $\sum_i R_{i N L i}=2\rho$. For the remaining terms, $\nabla_L N=-\kappa N-2h_i e_i$, the tangential part of the bracket is $(P_L-l)e$, and pairing $\nabla_{e_i}N$ with $\nabla_L e_j$ supplies $2h_i h_j$. Formula (F1) yields $2\rho-l:n=-2K_\gamma-\theta\tau+O(w^{5/6})$, exactly canceling the singular incoming shear. Since $aN\tau=O(w^{2/3})$ and $c_iNh=O(w^{5/6})$, the limiting trace satisfies
\[
 L_0\tau=-(\theta+\kappa)\tau
            -2\operatorname{div}_\gamma h+2|h|^2-2K_\gamma .      \tag{F5}
\]
Now $\delta\tau$ has damping $(2-C\epsilon)/v$ and the identical supremum argument, using $|\tau|\le C/v$, gives equality. Formula (F1) determines the corrected trace of $W_2-P$. All fields of (U1) now agree, and so do their first angular derivatives by their already established one-sided differentiability and equality as functions. In particular no third angular derivative of $E$ is needed to pass a derivative through $K_\gamma$ in (F1).

**Remaining application issue.** Equality of the actual marked front metric and shift still has to be established. The conclusion does not compare two solutions in unrelated optical gauges. The all-scale $O(1/v)$ assumptions matter in (F3) and (F5), because data on a single finite portion of the front would also require an initial value there.

