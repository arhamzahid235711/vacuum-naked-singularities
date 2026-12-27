# The fixed problem and its documentary record

The starting point for the publication branch is the [archival checkpoint](https://github.com/arhamzahid235711/vacuum-naked-singularities/tree/0c03fd2c651e419574a9b996eeac92c838524e3d),
commit 0c03fd2c651e419574a9b996eeac92c838524e3d, tree
791b49c9e5c2575a6c2ae3962ca6685bbbc7a4b3. The annotated tag
**checkpoint/0c03fd2** (tag object 4b317eb4fe4db94b1fafa7183169d1a4cb11ef54)
already named that commit when work began. The archived tree and its ancestry
retain the earlier proofs, failed approaches, source ledgers, calculations,
review records and [AI contribution history](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/PROVENANCE.md).

The following documents fix the scope, including the order of the quantifiers.
They are readable directly from the commit even if the branch layout changes.

| Record | SHA-256 of archived bytes |
|---|---|
| [Fixed question](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/research/multiscale/TARGET.md) | 8c9c59a6ce29bae11754e59532afeae79bb63949618085daeb24172857b59dad |
| [Theorem and assembly](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/research/multiscale/MS-theorem.md) | 87e06942445b25c7fffbe83da5110e7aa78dcf7265558a52c1e38e77cec2c59f |
| [Proof inventory](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/research/multiscale/DEPENDENCIES.md) | fa3ecc3e4c1e31d0596da7aa99046c0f4ee5681d9de0871d733e279b48816637 |
| [Principal source](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/manuscripts/ms/body.tex) | 009e4d5c3edf0fbe2118a5aec3e9a4b902570bd93a734cc4e577f85cc5069f96 |
| [200-page working manuscript](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/manuscripts/multiscale.pdf) | 7c014f9c52dc890aae247bd270f55444c7d56267e5d74c69363b4dac3dc32658 |

## Scope of the proposed theorem

1. Choose the desired large **finite** orders first. Choose the axial profile, the ratio margins, $0<a_0<1/100$, $r_*=a_0^2$ and the multiplier. For every sufficiently small fixed $\epsilon=d_\gamma\epsilon_{\rm SR}>0$, construct both of the following families. The first specifies exactly the projected geometric curls of the shift and the divergence of its symmetric trace-free derivative in the **original regular-axis directions**. The second specifies exactly the azimuthal shift $\epsilon\beta\partial_\phi$ in the conformal incoming chart, with the normalized four-tuple and its own induced scalar inputs. There is no simultaneous prescription. The source formulas are interpreted with the geometric signs and normalizations in the [vacuum identities](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/research/multiscale/GC-028-exact-data.md).
2. In each case retain the actual homogeneous interior, regular axis, vertex tetrad and affine junction. Use $W_0=1$ on the auxiliary exterior and frozen shear vanishing terminally at $v=a_0$. Retain the actual $u=-r_*$ sheet through the **whole** shifted overlap $a_0/2\le v\le a_0$ and the prescribed completion to $(q,1,0)$ for $v\ge2$. Fix the reference, its marking, the dilation by $r_*^{-1}$, affine origin and continuation before varying the repair radius. The shorter cutoff is a different example. The claim includes individual supplied interiors passing the corresponding regularity and geometric tests and fixed replacements of the continuation satisfying all specified radial, angular, clock and tail estimates. It does not identify an unspecified existential witness.
3. For **each** such fixed $D_0$, find $a_*>0$ and a family defined for **every** $0<a<a_*$ of smooth marked constraint-preserving vacuum cones $D_a$ with genuine regular vertices. No continuity of the selection in $a$ is required. Constants for the signed curvature estimate may depend on the fixed nonzero seed.

Use affine distance $\lambda$ on the physically marked generators, initial velocity $T+\xi^i E_i$ and unit sphere metric $q$. Set $\phi=(\det_q\gamma)^{1/4}$, $c=\phi^{-2}\gamma$, $S=c^{-1}\partial_\lambda c/2$. The vacuum constraint is $\phi''=-\phi\operatorname{tr}(S^2)/2$ with $(\phi,\phi')(0)=(0,1)$. The claimed convergence, as $a\downarrow0$, is

$$
\|\Delta c\|_\infty+\|\Delta(\gamma/\lambda^2)\|_\infty+
\|\Delta\phi'\|_\infty+
\sup_\xi\left(\int_0^\infty\lambda|\Delta S|_q^2\,d\lambda\right)^{1/2}\to0 .
$$

The ray supremum is outside the integral. Require $\inf_{a,\lambda,\xi}\phi'_a>0$, uniform convergence of the limiting slopes, and $\sup_\xi\|\Delta S\|_{L^p(0,\infty)}\to0$ for every $1\le p<6$. The slope is an optical quantity. The incoming reference has a separate Hawking mass estimate. No ADM charge is prescribed.

With $\sigma=\epsilon^2/64$, $\tau=\lambda/(1+\lambda)$, $G=(\gamma/\lambda^2,c,\phi/\lambda)$ and $\mathcal R=-\partial_\lambda S-2(\phi'/\phi)S$, the **same** family must satisfy, for all $0<\beta<\sigma$ and $1\le p<1/(1-\sigma)$,

$$
\|\Delta G\|_{C^{1,\beta}_{\tau,\xi}}+
\sup_\xi\|\nabla^2_{\tau,\xi}\Delta G\|_{L^p(0,1)}+
\|\Delta S\|_{C^{0,\beta}_{\tau,\xi}}+
\sup_\xi\int_0^\infty\lambda|\Delta\mathcal R|_q\,d\lambda\to0 .
$$

The second derivative uses the product connection. On every compact neighborhood of the **entire** rough cut in the positive affine cylinder the reference curvature fails to lie in joint $L^2(d\lambda\,dA_q)$, and the smooth curvature norms there must diverge.

## Global conclusions to be checked separately

* **Smooth family.** Every nonzero future null tangent at every interior point must generate an affinely parametrized physical geodesic on $[0,\infty)$. Every inward future normal to every positive affine cut, paired to $-2$ with its generator, must have infinite affine length. The marked end test requires that for each finite bound all such lengths on every sufficiently late cut exceed that bound. Only the first, all-interior conclusion licenses the four-null-segment argument. Require extension maximality among the specified collared developments and universality among regular competitors with locally spatial $\mathcal H^6$ interior and the stated boundary regularity.
* **Reference.** Show bounded inward lengths along some sequence of cuts tending to infinity, and extension maximality in the same collared class. The regular product must realize the entire renormalized affine range $[0,\infty)$ on each outgoing generator for $-1\le U<0$. Keep the comparison with a common earlier geometry and the weaker embedding statement distinct. The stronger marked-product assertion starts with the same **whole marked affine cut metric**, a homogeneous interior with regular axis, a joined $C^{1,\alpha}_z C^{64}_{U,\xi}$ chart with $C^{64}$ regular sides locally off the front and the full regular optical exterior in the specified class. Recover the cut, clock and agreement of the earlier geometry. None of these three is an extra initial hypothesis of that assertion.
* **Scope.** The full definitions of collared extensions, regular competitors, prescribed products and supplied realizations are those of the pinned statement and its cited tests. Arbitrary weak-development uniqueness, an asymptotically flat spacelike perturbation theorem, genericity and cosmic censorship in general remain outside the claim.

## Earlier reviews

The [review index](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/README.md) gives the precise historical scope. The [first integrated review](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/0bca917/referee.md), [second review](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/f97a898/referee.md) and [addendum](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/f97a898/addendum-14d72e9.md), [marked-cut review](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/15b38a9/referee.md), [supplied-family review](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/2b1807f/referee.md), [later review](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/ed98b84/referee.md) and [last addendum](https://github.com/arhamzahid235711/vacuum-naked-singularities/blob/0c03fd2c651e419574a9b996eeac92c838524e3d/audit/multiscale/ed98b84/addendum-a8d79da.md) are internal AI reviews of the named revisions. The last source revision reviewed was a8d79daa6deddef71c213dc21c15c21997d53c88. The earlier black-hole approximations have separate reviews and different conclusions. No earlier verdict covers this revision. None constitutes external peer review or a machine verification.

Recover the entire original working tree without changing the current checkout.

~~~sh
git worktree add --detach ../vacuum-archive 0c03fd2c651e419574a9b996eeac92c838524e3d
~~~
