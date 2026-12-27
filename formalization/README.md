# Scope of the Lean checks

[Horizon.lean](Horizon.lean) checks the HZ two-by-two determinant, an explicit unique solution and spectral lower bounds, the two TJ factors through order five, the degeneracy at order six, the formula for a positive lower bound on the unsigned coefficients, and the signed diagonal-product lower bound for the abstract finite recurrence (terminal_growth). The coefficient formula, PDE derivation, harmonic decomposition, function space estimates, implicit inversions and global geometry remain conventional mathematics. No result here proves the full Einstein statement.

[OpticalEnd.lean](OpticalEnd.lean) is separate. It checks the following implications of the multiscale paper.

* **GC-014a.** The cone inequality for an arbitrary tangent, including zero optical speed, the barrier derivative for a differentiable arc, and exclusion of the puncture under the barrier and size inequalities.
* **MS-5f.** Zero Cauchy values propagate in the scalar null equation for the conformal factor with bounded coefficient. The proof uses a weighted sum of squares.
* **MS-5f–g.** The reciprocal-square affine integral has an explicit divergent lower bound for every continuous positive factor bounded above by a constant times remaining parameter and every positive fixed normalization.

[SignedFront.lean](SignedFront.lean) checks two integration steps using the real-line measure. The [compilation log](../verification/f97a898/lean.log) includes the axiom checks.

* **MS-6c–d.** A continuous density on a strip bounded off its center by $C |x-c|^{\alpha-1}$, with $\alpha>0$, has absolute integral at most $2C h^\alpha/\alpha$ on the strip of half-width $h$. This tends to zero for arbitrary moving centers and widths tending to zero, with fixed $C,\alpha$. Apply with $\alpha=\sigma$ or to the $p$th power with $\alpha=1-p(1-\sigma)>0$.
* **MS-R6.** For $0<6\kappa<1$, the power $z^{-1+2\kappa}$ is integrable on a bounded interval from zero. A scalar density bounded below by a positive multiple of $z^{-2+6\kappa}$ on that interval is not integrable.

The uniform geometric upper and lower bounds are hypotheses of these deductions. Their derivation and the identification of curvature and the common first jet remain analytic arguments.

[MarkedCut.lean](MarkedCut.lean) checks the exclusion of a boost and the two maximum arguments of [MS-R7a](../research/multiscale/MS-R7-marked.md). See the [compilation log](../verification/marked/lean.log).

* For the transverse components use the two scalar rows of the complex commutator. With nonzero axial magnetic part their common determinant is positive. The remaining axial boost vanishes by invariance of the scalar derivative along the third spatial basis direction, with nonzero time derivative. Spatial derivatives of that scalar can be arbitrary.
* In each strict set, at $\rho=1$, put $h=-V$ on the shorter graph in the longer interior. Extend by zero. For $G=V+\rho h$ and $N=g^{-1}(d(\lambda-\Lambda),d(\lambda-\Lambda))$ one has $dG=L\,d(\lambda-\Lambda)$ on the graph with $L=V_\lambda>0$. In the other chart $O\,g^{-1}(dG,dG)=h-B+OQ$ with $O=\Omega^2>0$, $Q=|dh|_\gamma^2$ and $B$ the shift derivative. Thus $h-B+OQ=OL^2N$. The first case gives $N=0$ by invariance of the first graph. In the second, $N=k\Lambda_2$ and the rotation derivative $K$ of $h$ is $-LN$. These are the geometric hypotheses of `Side`. The proof takes maxima on a compact space and uses the two derivatives only at a positive maximum. No regularity of the extension across the edge of the strict set beyond continuity is used.

The code assumes these scalar identities, the geometric fields and regularity hypotheses. It does not identify a metric or construct the optical labels.

The identification of the null frame, the causal limit curve and extension arguments, the Einstein system and the assertion that every null geodesic encounters one of the classified endpoints are conventional proofs. No Lean claim about all geodesics or cosmic censorship is made.

Use the project toolchain Lean 4.19.0. The Mathlib release v4.19.0 is commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With Elan and a network connection run from this directory

```sh
lake update
lake exe cache get
./check.sh
```

With an existing checkout at that commit and its matching cache, set `MATHLIB_DIR` to the checkout and run `./check.sh`. This is the path used for the recorded cloud verification. Each file prints the dependencies on foundational axioms for the central algebraic results. There are no custom axioms or proof placeholders.
