# Internal review record

Three actual concurrent research agents were reassigned to separate reviews of the original 1,439-line manuscript in commit `e4552ba`. They were given the draft and review roles without an endorsement of the result. They had participated in the exploratory phase, so these reviews are not blind external peer review.

* [Referee 1](referee1.md) reconstructed the endpoint analysis, including a direct Ricci derivation.
* [Referee 2](referee2.md) tested the assumptions, the horizon recurrence, the vertex and causal claims, and the obstruction to stronger interpretations.
* [Referee 3](referee3.md) reviewed the geometric construction, clocks, cap, escaping congruence and completeness.

The original exterior-continuation argument for TJ was inadequate on its own. The paper now derives the regular radial equation on finite jets in [ricci.tex](../manuscripts/ricci.tex). The original spacelike calculation omitted two terms in the monopole and central value of the total conformal factor. The correction is recorded in [the spacelike review](spacelike-referee.md) and implemented in [spacelike.tex](../manuscripts/spacelike.tex).

Additional notes cover [the regular cone comparison](referee1-GC006.md) and two checks of the causal extension ([first](referee1-horizon.md), [second](GC-007-horizon-audit.md)). The reports record the versions reviewed. The early reports do not certify later sections or revisions. Algebraic verification scripts are in the [experiments](../experiments) directory. The internal reviews are research evidence, not assurance that the proposed results are correct.
