# Stability at a fixed scale and residual local trapping

## SP-011. A weak characteristic neighborhood admitting rough transverse derivatives

**Status.** Fixed-rectangle stability argument for the local result. Depends on SP-004, SP-006–SP-007 for a reference solution. The new weight is in the incoming face distance $z$. Constants may deteriorate arbitrarily as the fixed terminal scale $R$ tends to zero. No uniform open ball over all scales is asserted.

Fix $R>0$ for which the preceding construction gives a classical reference solution on $[0,T]\times[0,1]$ in $(\tau,z)$. Fix $0<\lambda<1/2$ and $0<\eta_*<2\lambda$. The weights below apply to differences of two solutions with exactly the same incoming data and corner fields, in the same frame gauge. The outgoing lapse is fixed. We will use regularity consistent with
\[
 X(0)=Y_0,\qquad
 \sup_{0<z\le1} z^{1-\lambda}\|\partial_z X\|_{H^N}<\infty .
 \tag{27}
\]
The profile here is $X(\delta z)$ in the original variable. For now assume it is smooth up to $z=0$. We prove continuous dependence on the reference, with constants independent of any higher transverse derivatives of this profile. Choose a fixed angular order $m\ge18$, a data order $N\ge m+10$ and make the SP-007 reference sufficiently regular for all these arguments. Incoming and outgoing faces need only have this finite reserve. At the end take smooth limits.

Write $D_*= \sup z^{1-\lambda}\|\partial_z\Delta X\|_{H^N}$. Then $\|\Delta X(z)\|_{H^N}\le D_* z^\lambda/\lambda$. On the initial outgoing face $\tau=0$, all fields in SP-004 except $H_4$ have differences $O_R(D_* z^\lambda)$ in $H^m$, and $H_4$ has difference $O_R(D_* z^{-1+\lambda})$. In fact the frame and trace equations on $C$ are ODEs with bounded coefficients, the torsion and incoming cross equations use at most two further angular derivatives, and both Codazzi identities, Gauss and curl determine $B_4,P_c,B_3$. The remaining $H_3$ follows by $z$ transport. The $H_4$ formula in SP-005 uses a single $\partial_z X$. The same reasoning bounds the individual profiles uniformly in this neighborhood with $H_4$ carrying the only singular weight. On $z=0$ all differences except $H_4$ vanish. For $V$ this follows from its $\tau$ equation and the fixed lapse, and for the frame connections from their definitions. These observations also apply at finite regularity by the smooth approximation below.

**Weighted estimate.** For fixed $R$ all the factors $d,q,f,g$ and their inverses are bounded if the metric stays close to the reference. Apply the following extra powers of $z$ to the multipliers of SP-006 in each row.

| Field | $\tau$ power | $z$ power |
|---|---:|---:|
| $H_4$ | $1-\eta_*$ | — |
| $B_4$ | $-\eta_*$ | $1-\eta_*$ |
| $P_c,B_3$ | $-\eta_*$ | $-\eta_*$ |
| $H_3$ | — | $-\eta_*$ |
| $\bar A,\bar E,V$ | $-1-\eta_*$ | — |
| $Y,Q,E,\bar V,\ell,W,e,\Gamma,M$ | — | $-\eta_*$ |

Let $\mathcal D_\tau,\mathcal D_z$ be the new energies of the difference, and $\mathcal D_z^-$ the part of the latter with negative exponent. Provisionally assume the difference in all fields except $H_4$ is at most a small fixed constant in $H^{m-1}$, and the same bound holds on $z^{1-\lambda}\Delta H_4$. When one solution is the smooth reference, all calculations use its angular bounds through order $m+1$ and these bootstrap bounds only.

The resulting local differential inequality is
\[
 \partial_\tau\mathcal D_\tau+\partial_z\mathcal D_z+
       \frac{\eta_*}{2z}\mathcal D_z^-
   \ \le C_R(\mathcal D_\tau+\mathcal D_z).
 \tag{28}
\]
Here are the checks at the singular powers. The powers of the two members of each Bianchi pair match in the angular principal terms. Differentiating the $z$ multiplier of $B_4$ costs $(1-\eta_*)z^{-\eta_*}$ times its energy density before the extra weight, controlled by its $\tau$ multiplier. Every other $z$ multiplier contributes the positive term $\eta_* \mathcal D_z^-/z$ on the left. For bookkeeping the norms controlled by the sum of both energies and this positive term have squared weights
\[
 H_4:\ z^{1-\eta_*},\qquad B_4:\ z^{-\eta_*},\qquad
 \text{all other variables}:\ z^{-1-\eta_*}.
 \tag{29}
\]
In (29) the high weight for $\bar A,\bar E,V$ comes from their $\tau$ energy. For the rest it is only a spacetime control.

The forcing $\Delta H_4$ in the $Y$ and $P_c$ equations is paired with $z^{-\eta_*}\Delta(Y,P_c)$. Split the latter weight as the product of $z^{(1-\eta_*)/2}$ and $z^{(-1-\eta_*)/2}$. Thus these terms are absorbed by any fixed small share of the good $z$ term plus $C_R\mathcal D_\tau$. The singular undifferentiated field $H_4$ may cost $O_R(z^{-1+\lambda})$ in the low norms used in commutators. In its own transport equation it couples to frame, shift and incoming connection differences with weight $z^{1-\eta_*} z^{-1+\lambda}$. This costs at most the product of the respective square roots of (29). In the $P_c$ equation $H_4$ multiplies $\bar Y$, whose difference has weight $z^{-1-\eta_*}$ from the $\tau$ energy. Thus $z^{-\eta_*}z^{-1+\lambda}\Delta P_c\,\Delta\bar Y$ is again bounded by a small share of the good $z$ term plus $C_R\mathcal D_\tau$. In the $B_4$ equation $H_4$ couples with power $z^{1-\eta_*}$, including the coefficient difference multiplying a derivative of the reference $H_4$. The resulting factor $z^{-\eta_*+\lambda}$ is harmless even in the sum of the two original energies. No other $z$ source contains $H_4$.

In the $\tau$ equations of $\bar A,\bar E,V$ the angular advection commutators with $\Delta W$ and the couplings to $H_3,B_3,P_c,E,\bar V,M$ are controlled by a small share of the good $z$ term plus $C_R\mathcal D_\tau$. No $B_4$ appears in these three equations. The angular principal commutators, the derivatives of the base multipliers, and every remaining nonsingular source are bounded as in SP-006. The logarithmic derivatives of $q$ use only the bounded fields, and the reference or the bootstrap low norm handles all factors except the top differentiated one. These observations justify (28), taking the small shares to sum to at most $\eta_*/2$. For a comparison of two rough limits the same calculation works two angular orders lower if both have the prescribed weighted bounds, because one may now use $z^{-1+\lambda}$ also for the needed higher angular derivatives of the second $H_4$. In particular (28) does not assume the regularity of a second physical $v$ derivative of $X$.

For smooth data first integrate from $z=b>0$ and let $b\downarrow0$. The $z$ boundary terms vanish since all relevant differences vanish on that axis. For rough data the same passage follows from the $O_R(z^\lambda)$ bound below and $\eta_*<2\lambda$. The $\tau=0$ energy is at most $C_R D_*^2$ after integration in $z$ by the initial estimates and integrability of $z^{-1-\eta_*+2\lambda}$. Multiplying by $\exp[-(2C_R+1)(\tau+z)]$ now yields both flux estimates
\[
 \sup_\tau\int_0^1\mathcal D_\tau(\tau,z)\,dz
 +\sup_z\int_0^T\mathcal D_z(\tau,z)\,d\tau\le C_R D_*^2 .
 \tag{30}
\]
The same estimate holds with the appropriate limits on every past subrectangle.

**Pointwise bounds.** At fixed $\tau$, use the $z$ equations for every variable except $H_4,\bar A,\bar E,V$. The $H_4$ contribution with one angular derivative is in $L^1_z H^{m-1}$ by
\[
 \int_0^y\|\Delta H_4\|_{H^m}\,dz
   \le C_R D_* \left(\int_0^y z^{-1+\eta_*}\,dz\right)^{1/2}.
\]
The other angular principal sources are in $L^1_z H^{m-1}$ by the same flux. Singular coefficients at low order cost $C_R z^{-1+\lambda}$, integrable for a Grönwall estimate. For a term of the form $\Delta\bar Y\,H_4$ the $\tau$ flux of $\Delta\bar Y$ controls $\int_0^1 z^{-1+\lambda}\|\Delta\bar Y\|_{H^{m-1}}\,dz$ by Cauchy–Schwarz. Coefficient differences multiplying the reference $\partial_xH_4$ are handled by the integrable coefficient in Grönwall. Thus these $z$ variables have $H^{m-1}$ error at most $C_R D_*$ pointwise.

At fixed $z$, integrate the $\tau$ equations of $\bar A,\bar E,V$. Their sources contain no derivative of another unknown except the advective angular derivative. The pointwise bound just proved and the initial estimates give $C_R D_*$ for this group as well. For $H_4$ commute up to $m-1$ angular derivatives in its $\tau$ equation. Its principal source $\Delta B_4$ in $H^m$ has $L^1_\tau$ size at most $C_R D_* z^{-(1-\eta_*)/2}$ by (30). The terms involving $H_4$ with no derivatives on it are controlled after multiplication by $z^{1-\lambda}$, and $1-\lambda-(1-\eta_*)/2>0$. Grönwall yields
\[
 \sup_{\tau,z}\left[
  \|\Delta U_{\ne H_4}\|_{H^{m-1}}+
  z^{1-\lambda}\|\Delta H_4\|_{H^{m-1}}\right]\le C_R D_*.
 \tag{31}
\]
Taking $D_*$ small closes the bootstrap. The reference need only be sufficiently regular for the difference calculation.

**Approximation and traces.** First for a smooth perturbation, the weighted bound does not control $H_4$ without the weight near zero. For this one fixed perturbation its smooth initial $H_4$ is bounded. Its $\tau$ equation gives an unweighted $H^{m-2}$ bound from the unweighted $B_4$ bound in (31). Thus smooth continuation follows as in SP-007 with a constant allowed to depend on this smooth perturbation. If the original reference has only finite regularity use common smooth incoming and corner approximations for both solutions. SP-007 and its normal derivative induction, with a larger starting angular order, give uniform bounds through the finite number of orders needed here for the smooth reference approximations. In particular all singular $z$ boundary differences at $z=0$ are still zero.

For general profiles in the closure of smooth profiles under the norm in (27), smooth on the axes first as above. The estimates are uniform. All fields except $H_4$ have continuous $z=0$ traces with error from that trace bounded by $C_R z^\lambda$ in lower angular orders. For the variables with $z$ equations this follows directly by (31) and integration of $C_R(1+z^{-1+\lambda})$, losing one angular derivative. For $\bar A,\bar E,V$ subtract their $\tau$ equations at $z$ and at zero, using the just established bounds and their initial values at $\tau=0$. Another angular derivative suffices. The same argument gives a modulus between positive $z$ cuts. The $\tau$ derivatives of the nonsingular variables are bounded in lower orders, as in SP-009. When commuting $\partial_\tau$ with the $z$ equations allow $\partial_\tau H_4=O_R(z^{-1+\lambda})$ from its equation. Each integral of this quantity converges. Equicontinuity of $H_4$ on compact positive $z$ intervals can be obtained by its $\tau$ equation, the modulus of its initial values, and that of $B_4$ and the connection fields. This needs no bound on $\partial_z H_4$.

By compactness and a diagonal subsequence one obtains a metric with continuous first derivatives up to the axes, solving the displayed equations there in integral form and in the interior. The curvature is locally integrable up to the axes. Indeed the connection formulas give the first metric derivatives, and the displayed Christoffel and curvature identities pass distributionally by uniform convergence of those derivatives and the integrable bound on $H_4$. If classical regularity away from the axes is desired, take the data to have a fixed number of continuous $v$ derivatives off zero with compact-subinterval convergence, and run the SP-007 normal induction on positive $z$ intervals. For the pure $\tau$ derivatives of the $z$ group the induction starts at zero, using the integrable $z^{-1+\lambda}$ bound after any required $\tau$ derivatives of $H_4$. For pure $z$ derivatives of the $\tau$ group it starts at $\tau=0$ on each positive $z$ interval. The reserved angular orders can be increased in advance. The limit is unique among solutions with these frame bounds, moduli and angular regularity by applying (28) two or more angular orders lower, taking the lower $z$ boundary to zero and using equal data. Hence solutions from this construction on overlapping rectangles agree there.

On a fixed positive $z$ interval the coefficients of (25) and their first two incoming derivatives vary continuously in this neighborhood, after taking finitely fewer angular derivatives. This follows by applying the same incoming derivative induction to differences, using (31) and the integrability of $z^{-1+\lambda}$. Thus strict trapping and the locally invertible graph equation of SP-010 persist in a sufficiently small neighborhood of the chosen pulse. This is a statement at one fixed scale, with no claimed lower bound on its radius as $R$ tends to zero.


## SP-012. Relative residuality of local trapping

**Status.** Topological consequence of SP-001–SP-011, subject to their stated hypotheses. This concerns fixed incoming data and fixed corner and gauge. It is not an assertion about genericity in a spacelike initial-value problem or about complete null infinity.

Fix a compact affine outgoing interval $[0,V_*]$ and choose the angular regularity as in SP-011, increasing all earlier finite reserves if needed. Let
\[
  0<\lambda<\frac{\kappa}{8(1+3\kappa/2)} .
\]
Write $\mathcal X$ for the affine space of profiles in the corner bundle with $X(0)=Y_0$ and
\[
 F_X(v)=v^{1-\lambda}\partial_v X(v)\in
 C^0([0,V_*],H^N),\qquad F_X(0)=0,\qquad
 X(v)=Y_0+\int_0^v w^{-1+\lambda}F_X(w)\,dw .
 \tag{32}
\]
Use the supremum norm on $F_X-F_{X'}$. One may add the seminorms for any fixed finite number of higher $v$ derivatives on $[1/j,V_*]$ for every $j$ with $1/j<V_*$. Impose the open condition of positivity of the resulting area factor on the compact cone. The space before imposing that condition is complete by the explicit integration map in (32). With the additional seminorms, a Cauchy sequence converges also on each compact subinterval away from zero, giving completeness in the associated countable family of seminorms. The open subset is Baire. Data smooth in $v$ up to the corner are dense by freezing the profile near zero, blending back on a doubled collar and smoothing on positive compact intervals. The error in (32) tends to zero because $\sup_{w\le a}\|F_X(w)\|_{H^N}\to0$. Angular smoothing can be done in the fixed bundle with finite partitions of unity. In smoothing the vacuum reference and the perturbed solution together one uses a common smooth corner approximant as in SP-011.

For this topology there exists a residual set of profiles for which one and the same local vacuum development contains strictly trapped coordinate spheres approaching $r=v=0$. It can also be required to contain local marginally outer trapped sections at the same sequence of scales, with the local invertibility of SP-010. The residual set is in this relative topology, with no incoming variation. No estimate on the distance between consecutive scales is claimed.

**Proof.** Given any $X\in\mathcal X$ satisfying the area condition, insert (8) on $[0,\delta]$ and blend back to $X$ on $[\delta,2\delta]$ as in SP-003. Call this profile $X^{(R)}$. The estimate on the pulse and its first scaled derivative yields
\[
 \|F_{X^{(R)}}-F_X\|_\infty
  \le C_\epsilon R^{\kappa/8}\delta^{-\lambda}
     +C_\lambda\sup_{w\le2\delta}\|F_X(w)\|_{H^N}
  \longrightarrow0.
 \tag{33}
\]
For the cutoff derivative use $\|X(v)-Y_0\|\le v^\lambda\sup_{w\le v}\|F_X(w)\|/\lambda$. The optional seminorm differences vanish eventually. The area condition remains true by the scalar ODE. The entire development on the strip of SP-007 depends only on the pulse portion. Thus for each sufficiently small $R$ the construction of SP-008 and SP-010 applies. On this strip $D_*$ from SP-011 is bounded by $\delta^\lambda\|F_{X'}-F_{X^{(R)}}\|_\infty$ for a nearby profile $X'$. Hence there is a neighborhood of $X^{(R)}$ in the given space with the same strict trapping and local graph conclusions. The implicit graph near radius $2R$ remains in an interval, say $[3R/2,5R/2]$, by taking the neighborhood sufficiently small and the seed sufficiently small. All events are on cuts $v\le\delta$.

For each integer $j$ take the union of all such neighborhoods over admissible $X$ and $0<R<1/j$ for which the construction works. The union is open and dense by (33). Their countable intersection is residual. Given a member of the intersection, pass to any subsequence of witnessing scales tending to zero. The strips are not required to be nested. Their intersections are past rectangles with the same initial data, and SP-011 uniqueness (in a common physical $v$ coordinate) identifies the solutions there. Their union in the fixed double-null chart is a single vacuum region up to the incoming face with the stated surfaces. If interior cuts are preferred, the terminal sphere can be moved slightly to smaller $v$ and larger $r$ using strictness and continuity. $\square$

The norm (32) controls the $C^{0,\lambda}_v H^N$ norm by integration. It also controls the $H^{1/2}_v H^N$ norm by the difference-quotient calculation in SP-003. Neither assertion gives smallness of the first transverse derivative of the shear in the unweighted $L^2_v$ norm. A profile that merely has an $O(v^\lambda)$ remainder need not obey the vanishing condition in (32), which is important for density.

### Background regularity test

The following implication suffices for membership. If in an affine parameter the background satisfies
$\|\partial_v X_{\rm bg}\|_{H^N}\le C v^{s_0-1}$ with $s_0>\lambda$, and it has the required positive-interval regularity, it belongs to (32). For the initial, unglued cone of RSR exterior §5 let $w$ denote their singular coordinate and $v=w^{1-2\kappa}/(1-2\kappa)$. In their Lemma 5.3 the prescribed tensor written with a right-pointing triangle has a limit with error $o(w^{\kappa/10})$ in a high angular order. Its equation is $w\partial_w U=\mathcal L U+G$ for a fixed first-order angular operator and fixed source. Thus $w\partial_w U$ itself has a limit one order lower. That limit must be zero by integration in $\log w$ and convergence of $U$. Subtracting it gives $w\partial_w U=o(w^{\kappa/10})$ in the lower order. The same argument by applying $\mathcal L$ repeatedly bounds all required finite conormal derivatives after the respective angular losses. The prescribed actual shear is obtained by symmetrizing with the outgoing metric, taking the trace-free part, multiplying by smooth corner factors and using a projected parallel frame. The metric and frame have bounded first $v$ derivative in the relevant angular order by the ordinary differential equations in the proof of RSR Proposition 5.1, with the proposition identified by its construction of the initial neighborhood in §5. Thus the rate $s_0=\kappa/(10(1-2\kappa))$ suffices on this initial cone, conditional on using the actual compatible trace as in SP-001.

On a different outgoing cone, such as the asymptotically flat continuation at $u=-\underline v^2$ in RSR §8, one must also verify the regularity after transport and any change of cuts. A compact-transport criterion is supplied below. The abstract residuality result uses only (32), independently of the way the background is checked.

