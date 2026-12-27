# MS. Approximation with nondegenerate limiting area

**Research draft.** The statement below assembles a candidate proof. In particular the proof of the uniform estimates, the verification of the background and the global construction require independent scrutiny. No verdict on an earlier paper is used as a mathematical hypothesis.

## Initial data, topology and comparison classes

A marked cone has a regular vertex with an orthonormal tetrad, and is parametrized by the future affine exponential map with initial velocities $T+\xi^iE_i$, $\xi\in\mathbb S^2$. Write $q$ for its unit direction metric. Identify the cuts by the generators. With $\lambda$ the affine distance, set
\[
 \phi=(\det_q\gamma)^{1/4},\qquad c=\phi^{-2}\gamma,\qquad
 S=\tfrac12 c^{-1}\partial_\lambda c,\qquad
 \phi''=-\tfrac12\operatorname{tr}(S^2)\phi,\quad
 (\phi(0),\phi'(0))=(0,1).
 \tag{MS.1}
\]
The last equation is the null constraint in vacuum. We compare only realizable data. In particular the metrics are positive on all nonzero cuts, with $\phi/\lambda$ bounded above and below, and the affine coordinate extends to infinity. On a shear-free tail the metric is $(A(\xi)\lambda+B(\xi))^2c_\infty(\xi)$ with $A>0$. The late cuts admit the exact round foliation specified in MS-5g. We use this characteristic notion of asymptotic flatness. We use no spacelike asymptotic charge as part of the definition.

For two data sets let $\Delta$ denote the difference after marking. Use the following distance, with all supremum tensor norms taken in $q$ and with $L^p$ taken separately on each ray:
\[
\begin{split}
 d_{\rm opt}={}&\|\Delta c\|_\infty+
 \|\Delta(\gamma/\lambda^2)\|_\infty+\|\Delta\phi'\|_\infty\\
 &+\sup_\xi\left(\int_0^\infty
           \lambda|\Delta S(\lambda,\xi)|_q^2\,d\lambda\right)^{1/2}.
\end{split}                                                    \tag{MS.2}
\]
This is a metric on marked cut data, with quotients extended at zero. Positivity of the normalized metric makes all algebraic operations continuous on the bounded nondegenerate sets used below. The quadratic term has no scale loss under a common constant dilation. The affine changes induced by a different fixed vertex tetrad preserve the topology, as verified in UE-006. In particular the ray supremum is outside the integral, which matters when the cut of low regularity moves. Additional unweighted convergence below is part of the result.

Use connected globally hyperbolic interiors with the marked cone attached as a closed past boundary of a Hausdorff second countable space. The whole future side near the vertex and ordinary one-sided neighborhoods at every finite cut are required. Every past-inextendible causal curve of the interior has a past endpoint on the cone. In the collared class the metric is at least $C^1$ in the interior, with the indicated one-sided regularity on the cone and vacuum in the distributional sense wherever classical regularity fails. Extensions are time-oriented isometric embeddings, $C^2$ on the interior, preserving the marking and identifying collars of every finite boundary point. Extension maximality means absence of a proper extension in this class. It entails no assertion of weak uniqueness. For the smooth approximants we also use the regular class MG, with $\mathcal H^6_{\rm space,loc}$ interiors, extendible $C^6$ metric in $C^7$ boundary charts and marked embeddings $C^1$ to the boundary. In that class maximality is universal over these data by MG.

The test of RSR Definition 1.1 uses the inward future null normal to an affine cut, paired to $-2$ with its affinely normalized generator. Failure of completeness at this end means a sequence of points on cuts going to infinity with their maximal inward null lengths bounded by a common finite constant. We will give a stronger positive conclusion on the smooth side, namely infinite length for every such normal geodesic.

## The reference family

We work with the geometric twisted self-similar prescription. The following specifies a subfamily and the precise input for applying the assertion to other members.

* Take the small nonflat self-similar vacuum interior from SR with a regular timelike centre. The original double-null variables are $U,V_R$, with the rough hypersurface $V_R=0$ and the centre $V_R=U<0$. For an explicit choice take the two axial curl seeds in GC-017a (1), at sufficiently small nonzero fixed amplitude. The angular cutoff width is fixed before the amplitude. The use of the SR interior theorem and of the local characteristic theorem in GC-016c is an external input.
* Use the homogeneous incoming data with $W_0=1$ and the compatible optical equations (2)–(3) of GC-010 on the original faces. Retain the classical bounded-ratio exterior and its actual $C^1$ junction in lapse-renormalized coordinates. The frozen shear is terminally zero at the small fixed parameter $a_0$. GC-017 constructs the data and checks the matching for the explicit seeds. GC-010 and GC-016 give the estimates through the spatial section. The equations are specified geometrically because some arXiv displays disagree with the null structure equations under their stated conventions. A nontrivial solution of mutually incompatible corner equations is not being assumed.
* Dilate so that the marked outgoing sheet $U=-a_0^2$ becomes $U=-1$. Use the entire outgoing sheet from its regular vertex through an open neighborhood of $U+V_R=0$. Append controlled regular data as in GC-017e or UE-006 §1. More generally on the fixed regular interval from this neighborhood through $L_b+2$ require $c-q$ small in $C^{87}$ and $\phi-\lambda$ small in $C^{86}$, with $c$ constant in $\lambda$ after $L_b$, and $\phi'>0$. The earlier construction is retained on an actual open crossing collar. These bounds apply in the natural near-flat marking.

Equivalently, the approximation argument starting at UE-001 applies to any fixed previous construction supplying the punctured-ball bounds (1) of GC-010, the affine conormal estimates and matched traces of GC-011, the regular homogeneous core of GC-015 with a nonflat cell, the common geometry and margins of UE-004, and this controlled regular completion. These are verification conditions on the reference, independent of existence of the approximants. The source checks for the explicit seeds use neither the far exterior theorem nor an assumption of instability.

## Theorem MS

For the family above with sufficiently many finite derivatives and sufficiently small fixed size, the following statements hold, subject to the stated external theorems.

1. The reference data have an extension-maximal development in the collared class, with incomplete future null infinity at the designated end. An already given RSR extension with the same earlier piece, the common regular crossing germ and the later regularity and past condition in MS-R4 embeds over that piece in this development. For such an extension that is itself maximal this gives equality up to marked isometry.
2. There are smooth constraint-preserving marked vacuum cone data from genuine regular vertices, converging to these reference data in $d_{\rm opt}$ and also with
\[
 \sup_\xi\|\Delta S(\,\cdot\,,\xi)\|_{L^p(0,\infty)}
             \longrightarrow0\quad(1\le p<6),\qquad
        \|A_j-A\|_\infty\longrightarrow0.
 \tag{MS.3}
\]
In the natural normalization $\inf_{\lambda,\xi,j}\phi'_j>0$. In particular all late radii are comparable to affine distance by constants independent of the approximation.
3. Each member of this sequence has a future null geodesically complete development which is extension-maximal in the collared class. Its maximal regular development has complete future null infinity in the specified test. Thus for each such fixed reference and **every** neighborhood of its marked data in (MS.2) there are smooth admissible data in that neighborhood with a complete end.

This is a sequence statement at the specified data. It says nothing about an open dense set, perturbations small in a uniform transverse derivative norm, or generic censorship. The punctured spacelike ball used in the proof is an auxiliary local initial surface. It is not a complete asymptotically flat Cauchy data set. No trapped surface criterion is invoked.

## Assembly of the proof

**Order of choices.** Use $k=300$ in the central evolution, $m=106$ in GC-013, at least $J=600$ usable orders in the background after the finite losses, and the still larger auxiliary angular orders of GC-016b and GC-017c as needed. In particular the angular transport bound of GC-017c must apply through the highest order used for the original profile. Take $V_b=3,L=24$, set the ball radius before cutting to $4L=96$, and choose $a_0$ small enough that $48a_0^2<a_0$ with a strict margin, as well as small enough for GC-010. The angular profile, the intervals for collars, the comparison working charts and the end of the tail in near-flat units are fixed. A collar width may always be chosen first in the flat problem, then decreased by a fixed factor for the small-data perturbation. Take $M$ fixed sufficiently large to include the launch margins, $c_o$ in the spatial collar and $c_*>0$ as in UE-005–006. Choose the seed amplitude small enough for all strict bounds below. In this order the constants may depend on the fixed choices, but none of the uniform estimates deteriorates with the number of shells. Only after these choices send the filling radius $a$ to zero. Nonuniform constants in the fixed-seed limiting shear and in the smooth continuation for an individual repair do not enter a required uniform smallness threshold.

**MS-I. Repair and its actual size.** GC-010, GC-011 and GC-015–017 supply the data on the larger punctured ball and the old solution on the pre-truncation portion. This permits a comparison through $V^-=2$ strictly inside the available $V^-\le3$, including the marked vertex at $5/3+O(\varepsilon)$. UE-001 gives smooth constrained data in the ball and classical Cauchy collars in both time orientations. Let $D_a(r)$ denote the sum of the $C^{k+10}$ norms on $1/2<|z|<2$ of the Cartesian components of $(\Delta g(rz),r\Delta K(rz))$ of those initial data. For $0<r<L/2$,
\[
              D_a(r)\le C\epsilon_0\min(1,(a/r)^d),\qquad 0<d<1.
 \tag{MS.4}
\]
Here $d$ is chosen once in the repair. For $r< a/2$ use the regular ball estimate at scale $a$ on the new data, since scaling by $r/a$ costs no negative power, and the punctured estimate at scale $r$ on the old data. The comparable scales use the same finite cover and the outer scales the inverse estimate. Consequently for $\sigma>0$,
\[
\begin{split}
 \sup_{0<r<L/2} r^\sigma D_a(r)&\le C_{\sigma,L}\epsilon_0 a^{\min(\sigma,d)},\\
 \int_0^{L/2} r^{2\sigma}D_a(r)^2\,\frac{dr}{r}
 &\le C_{\sigma,L,d}\epsilon_0^2a^{2\min(\sigma,d)}
        (1+\mathbf1_{\sigma=d}|\log a|).
\end{split}                                                     \tag{MS.5}
\]
Indeed the portion through $Ma$ is at most $C\epsilon_0^2(Ma)^{2\sigma}/(2\sigma)$, and the remainder is the integral of $C\epsilon_0^2 a^{2d}r^{2(\sigma-d)-1}$. No smallness of $\sup_r D_a(r)$ tending to zero follows. At a fixed positive scale, the comparison of the initial collars for $a>0$ uses **continuous dependence**. Exact geometric uniqueness never equates the repaired and unrepaired developments on the strength of (MS.4).

**MS-II. Two uniform evolutions.** Use MS-2a–g with UE-002–003 from the central patch at $V_i=Ma$ and the scaled collars of MS-I. The annular current and the regular cap current are estimated simultaneously, with top consisting of an incoming null piece and a spacelike ball. The coefficient recovery includes an angular derivative of each of the two shears. The initial contribution to the squared bound at $R$ is at most $C_M\epsilon_0^2(Ma/R)^\delta$ for a fixed $\delta>0$. The other terms are bounded by the small source and the absorbable terms of UE-002. This is an estimate of one metric at a time. The ordinary regularity induction and the earlier characteristic strip in UE-003 allow extension of each individual smooth solution as long as the improved bounds hold. Apply this separately with the two signs of the second form. Identify the common spatial collar using the identical repaired data.

**MS-III. Comparison in the physical past.** On compact positive-scale domains take the limit in the coordinates of UE-004, first off $u=0$. On the reversed exterior use $0<v<v_0<3$, the initial face $y=-v$, and the common region $y<\min(f_1,f_2)$ above that face. The complete past-curve argument of GC-014a, including the tapered past collar at both ends of the punctured face, is required. In particular for **every** causal curve in the relevant direction the function $uv^{-C\varepsilon}$ is nondecreasing in the evolution direction, including the null portions with $dv=0$. The missing spatial point is excluded for the past of any fixed exterior point. Cauchy uniqueness applies to the two identical limiting punctured data sets. The resulting equality up to the smaller graph and the null minimum estimate identify the graphs themselves.

In the parallel front frame use $\mathcal P=C_{\bar m}B_m$ and the list $\mathcal T$ of GC-013a. In particular $W_2-\mathcal P$ is bounded in $C^{0,2/3}_u C^{108}_{v,\omega}$ locally on positive scales and converges along the extracted subsequence in $C^{0,\beta}_u C^{107}_{v,\omega}$ for $\beta<2/3$. Its trace and those of $W_3,W_4$ agree with the reference. The singular shear does not have to be assigned a trace to take these limits. GC-013b–c specifies the strong connection convergence, the interpretation of the differentiated extreme component, the products and the vanishing contributions of strips for the comparison current. Thus no independent defect measure is prescribed at the hypersurface. GC-014b–c uses the resulting trace data and the regular central comparison to give a homogeneous contraction on the positive side. UE-004 records the order reserve for the resulting strong convergence. The physical future solution has no such interior identification imposed on it.

**MS-IV. The global cone.** Use the regular vertices and the exponential maps of UE-005. In particular a coordinate sheet on the perturbed annulus is insufficient to make this choice. At positive distance from the crossing use regular dependence. Across the moving cut take $u$ as independent variable and then invert the affine map separately along each generator. The squared integral in (MS.2) on a vertex interval of length $\eta$ is bounded by $C\varepsilon^2\eta^4$ for each shear separately. On the $\eta$ strip about its own crossing it is bounded by $C\varepsilon^2\eta^{2/3}$. The cut locations converge uniformly, so at fixed $\eta$ the union of both strips lies eventually in the strip of width $2\eta$ about each. The difference is bounded there by twice the sum of the individual squares. Taking $a\downarrow0$ first and then $\eta\downarrow0$ excludes any order-one contribution to this norm from the core. This also explains the distinction between (MS.5) and the physically measured norm on the marked data. On the regular interval and shear-free tail use the smooth splice, the affine ODE and the clock of UE-006. The convergence of both tail coefficients gives the uniform claim on the unbounded interval. (MS.1) and nonnegativity give $\phi_j'\ge1-C\varepsilon^2$ from the global integral and $\phi_j\le\lambda$, uniformly in each ray. This proves (MS.2)–(MS.3) for the new cone data.

**MS-V. Future development and reference.** For every retained index the overlap of UE-006 supplies actual vacuum data at the join, with the same affine origin after front subtraction. Apply GC-012 and MS-5a–d to the physical future solution. This gives the entire regular region up to a spacelike ball behind the front, through its compactified boundary. Apply MS-5e–h on that ball and on the part below it, including the original compact region. The conformally reduced extension uses arbitrary data outside the ball only for a finite auxiliary wave problem. All physical conclusions are in its domain of dependence. In particular completeness follows from the affine parameter transformation, not from convergence to any reference or from a local trapping argument. MG is used for the universal regular maximal comparison.

Finally MS-R1 uses only the open regular side $u<0$ of a future subsequential limit, with its common past collar and marked free data. It gives bounded inward lengths on the reference. The nontrivial curvature cell of GC-017b gives nonidentity holonomy in MS-R2. MS-R3 excludes all future exits in the collared class. The comparison with any preassigned far development with the extra hypotheses in part 1 uses MS-R4. Its data coincide exactly. No assertion of uniqueness through a rough cone for arbitrary weak vacuum metrics enters this comparison. This completes the reduction to the component proofs. $\square$
