# Numbered statements and formal coverage

This index links the full statements in the [manuscript](../paper/main.pdf) to checked components or open obligations. See the [mathematical concordance](formalization-map.md) for definitions, hypotheses and derivations.

The [principal proposition](principal.md) specifies the intended conclusion. It has no end-to-end Lean proof. Each entry distinguishes a proof obligation, partial argument, proved implication with missing geometric hypotheses, or context requiring no separate proof. Complete status requires a proof and an independent correspondence review. No entry has that status.

The index includes definitions, assumptions and remarks. Unnumbered arguments and external results need additional checks. The [records](claims.json) bind each entry to the TeX statement with whitespace normalized. A fingerprint does not cover ambient conventions, referenced hypotheses or a subsequent proof. Regenerate with the [correspondence script](../verification/correspondence.py).

## Section 2

### [Definition 2.1](../paper/sections/statement.tex#L92-L100) · Collared extension

**Definition, assumption or explanatory remark** · [Page 6](../paper/main.pdf#page=6)

[`Vacuum.Global.Attachment`](../formalization/Vacuum/Global/Attachment.lean), [`Vacuum.Global.Attachment.MarkedImage`](../formalization/Vacuum/Global/Attachment.lean), [`Vacuum.Instability.Cone.maximal`](../formalization/Vacuum/Instability/Development.lean), [`Vacuum.Instability.Attached.embedding`](../formalization/Vacuum/Instability/Attachment.lean)

The current statement tests open marked embeddings and C² interior isometries. Audit the boundary chart formulation and its equivalence to the collared extension class.

### [Definition 2.2](../paper/sections/statement.tex#L110-L123) · Null lengths

**Definition, assumption or explanatory remark** · [Page 6](../paper/main.pdf#page=6)

[`Vacuum.Global.CompleteEnd`](../formalization/Vacuum/Global/EndLength.lean), [`Vacuum.Global.IncompleteEnd`](../formalization/Vacuum/Global/EndLength.lean), [`Vacuum.Global.PhysicalAtlas.NC`](../formalization/Vacuum/Global/Geodesic.lean), [`Vacuum.Global.PhysicalAtlas.NC.complete_end`](../formalization/Vacuum/Global/NormalLength.lean), [`Vacuum.Instability.Cone.lengths`](../formalization/Vacuum/Instability/Normal.lean), [`Vacuum.Instability.Interior.nullComplete`](../formalization/Vacuum/Instability/Interior.lean)

The marked and interior tests have distinct definitions on physical spacetimes. The physical atlas, the affine launch and the starting charts still have to be identified in the construction.

### [Proposed theorem 2.3](../paper/sections/statement.tex#L250-L331) · Approximation at a fixed marked cone

**Outstanding proof obligation** · [Page 7](../paper/main.pdf#page=7)

[`Vacuum.Fixed.cutoff_solutions`](../formalization/Vacuum/Fixed/LabelSolutions.lean), [`Vacuum.Flow.Optical.cone_profiles`](../formalization/Vacuum/Vertex/Optics.lean), [`Vacuum.Band.finite_optics`](../formalization/Vacuum/Splice/Finite.lean), [`Vacuum.Global.PhysicalAtlas.Joined.nc`](../formalization/Vacuum/Global/JoinedFuture.lean), [`Vacuum.Global.Ambient.HomogeneousFront.maximal`](../formalization/Vacuum/Global/HomogeneousFront.lean), [`Vacuum.Instability.Principal`](../formalization/Vacuum/Instability/Statement.lean), [`Vacuum.Instability.Realization`](../formalization/Vacuum/Instability/Approximation.lean), [`Vacuum.Instability.Approximation`](../formalization/Vacuum/Instability/Approximation.lean)

Principal defines a proposition. It has no proof. In particular neither existence assertion, the uniform family of vacuum developments, the complete reference construction nor the causal coverage has been discharged. Exact equivalence of the formal definitions to all clauses awaits independent review.

## Section 3

### [Lemma 3.1](../paper/sections/evolution.tex#L22-L61) · Repair of a punctured ball

**Partially formalized argument** · [Page 12](../paper/main.pdf#page=12)

[`Vacuum.Repair.Newton.source_mass`](../formalization/Vacuum/Repair/Fundamental.lean), [`Vacuum.Repair.Newton.Input.localPower`](../formalization/Vacuum/Repair/Single.lean), [`Vacuum.Repair.Newton.Input.uniform`](../formalization/Vacuum/Repair/Single.lean), [`Vacuum.Repair.Newton.inverse`](../formalization/Vacuum/Repair/Schauder.lean), [`Vacuum.Repair.Potential.inverse`](../formalization/Vacuum/Repair/Schauder.lean), [`Vacuum.Repair.Problem.fixed`](../formalization/Vacuum/Repair/FixedPoint.lean), [`Vacuum.Repair.Problem.corrected_size`](../formalization/Vacuum/Repair/FixedPoint.lean), [`Vacuum.Repair.Problem.vacuumAt`](../formalization/Vacuum/Repair/Positive.lean), [`Vacuum.Repair.spatial_repair`](../formalization/Vacuum/Repair/Spatial.lean), [`Vacuum.Repair.Wave.Law.growth`](../formalization/Vacuum/Repair/OneStep.lean), [`Vacuum.Repair.Wave.Launch.higher`](../formalization/Vacuum/Repair/Launch.lean), [`Vacuum.Repair.Wave.Launch.jets`](../formalization/Vacuum/Repair/Launch.lean), [`Vacuum.Repair.Wave.local_existence`](../formalization/Vacuum/Repair/LocalExistence.lean), [`Vacuum.Repair.Wave.local_unique`](../formalization/Vacuum/Repair/InteriorPatch.lean), [`Vacuum.Repair.Wave.local_stability`](../formalization/Vacuum/Repair/LocalStability.lean), [`Vacuum.Repair.Hyper.Development.solution`](../formalization/Vacuum/Repair/SecondOrder.lean), [`Vacuum.Repair.Hyper.wave_cauchy`](../formalization/Vacuum/Repair/WaveCauchy.lean), [`Vacuum.Repair.Einstein.Reduced.vacuum`](../formalization/Vacuum/Repair/GaugePropagation.lean), [`Vacuum.Repair.Einstein.uniform_launch`](../formalization/Vacuum/Repair/Realized.lean), [`Vacuum.Repair.Einstein.spacelike_cauchy`](../formalization/Vacuum/Repair/UniformRepair.lean), [`Vacuum.Repair.Einstein.Realized.isometry`](../formalization/Vacuum/Repair/ScaleOverlap.lean), [`Vacuum.Repair.Einstein.fixed_annulus_cauchy`](../formalization/Vacuum/Repair/ShellCauchy.lean)

The harmonic charts agree on physical overlaps of a single repair. Different repairs have Cauchy jets on fixed interior annuli. Obtain Raw (n+6) for the intended reference and pass to the chosen limiting geometry.

## Section 5

### [Lemma 5.1](../paper/sections/evolution.tex#L909-L915) · Improvement on all available shells

**Partially formalized argument** · [Page 21](../paper/main.pdf#page=21)

[`Vacuum.Geometry.Spin.Spherical.Calc.commuted_shell`](../formalization/Vacuum/Geometry/CommutedShell.lean), [`Vacuum.Geometry.Spin.Spherical.Calc.word_integral`](../formalization/Vacuum/Geometry/WordIntegral.lean), [`Vacuum.Geometry.Spin.Spherical.Round.angular_signed`](../formalization/Vacuum/Geometry/AngularSigned.lean), [`Vacuum.Geometry.Spin.Spherical.Round.tilted_upgrade`](../formalization/Vacuum/Geometry/RoundTileUpgrade.lean), [`Vacuum.Geometry.Spin.Spherical.Round.incoming_closed`](../formalization/Vacuum/Geometry/IncomingClosed.lean), [`Vacuum.Geometry.Spin.Spherical.Calc.geometry_sobolev`](../formalization/Vacuum/Geometry/GaugeSobolev.lean), [`Vacuum.Geometry.Spin.Spherical.Round.frame_closed`](../formalization/Vacuum/Geometry/FrameClosed.lean), [`Vacuum.Geometry.Spin.Spherical.Calc.weighted_recovery`](../formalization/Vacuum/Geometry/WeightedRecovery.lean), [`Vacuum.Geometry.Spin.Spherical.Calc.annular_recovery`](../formalization/Vacuum/Geometry/AnnularRecovery.lean), [`Vacuum.Geometry.Spin.Spherical.Round.annular_current`](../formalization/Vacuum/Geometry/AnnularCurrent.lean), [`Vacuum.Geometry.Spin.Spherical.Round.clocks_closed`](../formalization/Vacuum/Geometry/ClockClosed.lean), [`Vacuum.Geometry.Spin.Spherical.Round.origin_reserve`](../formalization/Vacuum/Geometry/OriginLift.lean), [`Vacuum.Geometry.Spin.Spherical.Round.Front.dyadic_recovery`](../formalization/Vacuum/Geometry/FrontRecovery.lean), [`Vacuum.Geometry.Spin.Spherical.Round.Front.actual_frames`](../formalization/Vacuum/Geometry/FrontGauge.lean), [`Vacuum.Geometry.Spin.Spherical.Round.Front.physical_contraction`](../formalization/Vacuum/Geometry/FrontPhysicalGain.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.first_measurements`](../formalization/Vacuum/Geometry/LaunchHigh.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.FrontData.first`](../formalization/Vacuum/Geometry/LaunchTrace.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.outer_flux`](../formalization/Vacuum/Geometry/CollarFlux.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.outer_frame`](../formalization/Vacuum/Geometry/CollarMass.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.doubled_current`](../formalization/Vacuum/Geometry/DoubledCurrent.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.negative_current`](../formalization/Vacuum/Geometry/NegativeCurrent.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.exterior_chain`](../formalization/Vacuum/Geometry/ExteriorChain.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.Evolved.assembled`](../formalization/Vacuum/Geometry/FrontBalance.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.Evolved.strict`](../formalization/Vacuum/Geometry/CombinedPrice.lean), [`Vacuum.Geometry.Spin.Spherical.Launch.Evolved.low_slope`](../formalization/Vacuum/Geometry/OriginPay.lean)

The negative chain and interior recovery improvements depend on the optical charts, their actual curvature mass, and initial and transition estimates. Supply these, control the top shift and transverse derivatives and close the full annular and central continuation.

## Section 6

### [Theorem 6.1](../paper/sections/evolution.tex#L1639-L1648) · Uniform domain of evolution

**Outstanding proof obligation** · [Page 29](../paper/main.pdf#page=29)

[`Vacuum.Repair.Einstein.Cluster.core_retained`](../formalization/Vacuum/Repair/UniformRepair.lean), [`Vacuum.Repair.Einstein.Cluster.shell_retained`](../formalization/Vacuum/Repair/UniformRepair.lean)

The initial harmonic charts cover explicit core and shell collars. Optical overlaps, the scale-uniform common domain and continuation through all shells remain open.

## Section 8

### [Lemma 8.1](../paper/sections/interface.tex#L255-L268) · Regular trace list

**Partially formalized argument** · [Page 36](../paper/main.pdf#page=36)

[`Vacuum.Geometry.Spin.Spherical.Calc.U1.uniform`](../formalization/Vacuum/Geometry/TraceUniform.lean), [`Vacuum.Geometry.Spin.Spherical.Calc.U1.extract`](../formalization/Vacuum/Geometry/TracePatch.lean)

The U1 trace estimates and patch extraction use high bounds and smooth charts. The other side, the complete set of tangential orders, identification and compactness of the evolving metrics still require proof.

### [Lemma 8.2](../paper/sections/interface.tex#L358-L371) · A first improvement for the extreme curvature

**Partially formalized argument** · [Page 37](../paper/main.pdf#page=37)

[`Vacuum.Extreme.signed_strip`](../formalization/Vacuum/Analysis/SignedStrip.lean)

This estimates a model of the signed row with drift assumptions. The preliminary power estimate in the lemma is earlier and requires different hypotheses.

## Section 9

### [Proposition 9.1](../paper/sections/interface.tex#L639-L647) · Exterior identification

**Partially formalized argument** · [Page 40](../paper/main.pdf#page=40)

[`Vacuum.Global.Restart.spacelike`](../formalization/Vacuum/Global/SpacelikeRestart.lean)

Local isometric continuation through a level does not establish the tapered domain of dependence, limiting-data equality or identification of the exterior front.

### [Lemma 9.2](../paper/sections/interface.tex#L850-L856) · Recovery without prescribing the transverse shear

**Partially formalized argument** · [Page 42](../paper/main.pdf#page=42)

[`Vacuum.Cap.Comparison.Face.incoming_bound`](../formalization/Vacuum/Cap/PhysicalHodge.lean), [`Vacuum.Cap.Comparison.Face.outgoing_bound`](../formalization/Vacuum/Cap/PhysicalHodge.lean), [`Vacuum.Cap.Comparison.Face.Cut.incoming`](../formalization/Vacuum/Cap/CutEstimate.lean), [`Vacuum.Cap.Comparison.Face.Cut.outgoing`](../formalization/Vacuum/Cap/CutEstimate.lean), [`Vacuum.Cap.Comparison.Sheet.incoming_gain`](../formalization/Vacuum/Cap/IncomingRecovery.lean), [`Vacuum.Cap.Comparison.Sheet.angular_recovery`](../formalization/Vacuum/Cap/LaterSheet.lean), [`Vacuum.Cap.Comparison.Sheet.signed_recovery`](../formalization/Vacuum/Cap/SheetCost.lean), [`Vacuum.Cap.Comparison.physical_recovery`](../formalization/Vacuum/Cap/PhysicalRecovery.lean), [`Vacuum.Cap.Comparison.annular_slab`](../formalization/Vacuum/Cap/FrontPass.lean), [`Vacuum.Cap.select_pair`](../formalization/Vacuum/Cap/SelectedPair.lean), [`Vacuum.Cap.Facing.moving`](../formalization/Vacuum/Cap/Facing.lean), [`Vacuum.Cap.Behind.matched`](../formalization/Vacuum/Cap/NegativeContact.lean), [`Vacuum.Cap.actual_slab`](../formalization/Vacuum/Cap/ActualSlab.lean)

Actual slab comparison uses three high shells, matching of the gauges and agreement of the limiting regular negative regions. Supply these for the family including the s=1/5 edge, then join the central estimate.

### [Proposition 9.3](../paper/sections/interface.tex#L1109-L1115) · Uniqueness on the timelike side

**Partially formalized argument** · [Page 44](../paper/main.pdf#page=44)

[`Vacuum.Cap.Comparison.annular`](../formalization/Vacuum/Cap/Annular.lean), [`Vacuum.Cap.Comparison.Windows.blended_gauss`](../formalization/Vacuum/Cap/CurrentGauss.lean), [`Vacuum.Cap.Comparison.signed_window`](../formalization/Vacuum/Cap/PhysicalRecovery.lean), [`Vacuum.Cap.shells`](../formalization/Vacuum/Cap/ShellSelection.lean), [`Vacuum.Cap.actual_slab`](../formalization/Vacuum/Cap/ActualSlab.lean)

The limiting face terms are controlled from the high shells, chart matches and negative-side identification. The shrinking tube, central comparison and realized hypothesis checks are outstanding.

## Section 10

### [Remark 10.1](../paper/sections/interface.tex#L1548-L1584) · A planar vacuum example

**Outstanding proof obligation** · [Page 48](../paper/main.pdf#page=48)

No mapped declaration.

The computation for a particular Lipschitz plane metric with a jump of the transverse trace-free derivative has no corresponding distributional calculation in Lean.

## Section 11

### [Proposition 11.1](../paper/sections/continuation.tex#L219-L234) · Marked data through the spatial collar

**Partially formalized argument** · [Page 51](../paper/main.pdf#page=51)

[`Vacuum.Flow.Optical.crossing_band`](../formalization/Vacuum/Flow/CrossingBand.lean), [`Vacuum.Flow.Optical.start_data`](../formalization/Vacuum/Vertex/Compact.lean), [`Vacuum.Band.finite_optics`](../formalization/Vacuum/Splice/Finite.lean)

The optical estimates require the regular launch, the chartwise metric and derivative bounds and the reference congruence. Enclosure of the repaired solution and the estimates on that actual family remain.

## Section 13

### [Assumption 13.1](../paper/sections/continuation.tex#L611-L625) · Regular completion

**Definition, assumption or explanatory remark** · [Page 55](../paper/main.pdf#page=55)

[`Vacuum.Flow.Optical.EndSection`](../formalization/Vacuum/Vertex/FiniteSamples.lean), [`Vacuum.Instability.Design.retained`](../formalization/Vacuum/Instability/Completion.lean)

The formal tail hypotheses concern compactified regularity and the scalar ray equation. The regular overlap, clock, derivative budgets and round slicing in this assumption have additional content.

### [Proposition 13.2](../paper/sections/continuation.tex#L633-L649) · Continuation of the actual rays

**Partially formalized argument** · [Page 55](../paper/main.pdf#page=55)

[`Vacuum.Optical.Ray.Straight.slope_two`](../formalization/Vacuum/Optical/Straight.lean), [`Vacuum.Flow.Optical.tail_data`](../formalization/Vacuum/Vertex/FiniteSamples.lean)

Two finite cuts determine convergence of a shear-free end with the scalar constraint. Constructing the smooth continuation with exact overlap and the controlled optical and conformal gauges is open.

## Section 14

### [Lemma 14.1](../paper/sections/signed.tex#L40-L50) · Uniform recovery of the exterior trace

**Outstanding proof obligation** · [Page 60](../paper/main.pdf#page=60)

No mapped declaration.

Compactness of the rescaled solutions, exterior identification, and uniform recovery of the three trace jets for all large ratios to the core size are open.

### [Lemma 14.2](../paper/sections/angular.tex#L27-L48) · Forward angular distortion

**Formalized implication with outstanding hypotheses** · [Page 61](../paper/main.pdf#page=61)

[`Vacuum.Axial.choose_metric`](../formalization/Vacuum/Analysis/AxialProfile.lean), [`Vacuum.Axial.uniform_distortion`](../formalization/Vacuum/Analysis/AxialGrowth.lean), [`Vacuum.Axial.all_slots`](../formalization/Vacuum/Analysis/SlotFlow.lean), [`Vacuum.Exterior.Rotation.mixed`](../formalization/Vacuum/Exterior/SphereFlow.lean), [`Vacuum.Exterior.Rotation.distortion`](../formalization/Vacuum/Exterior/FirstVariation.lean), [`Vacuum.Exterior.Rotation.chart_growth`](../formalization/Vacuum/Exterior/Distortion.lean), [`Vacuum.Exterior.Rotation.invariant`](../formalization/Vacuum/Exterior/InvariantDisk.lean), [`Vacuum.Exterior.Rotation.drift_lipschitz`](../formalization/Vacuum/Exterior/PolarLipschitz.lean), [`Vacuum.Exterior.Latitude.Sample.Cluster.zero`](../formalization/Vacuum/Exterior/LimitVelocity.lean), [`Vacuum.Exterior.Latitude.Sample.Cluster.area_error`](../formalization/Vacuum/Exterior/AreaGap.lean), [`Vacuum.Exterior.Latitude.Sample.Conformal.recovery`](../formalization/Vacuum/Exterior/ConformalDamping.lean), [`Vacuum.Exterior.Latitude.Sample.Uniform.profile`](../formalization/Vacuum/Exterior/Pinching.lean)

The signed profile follows from the supplied conformal prescription. Verify it for the projected prescription and transfer to the evolving fields.

### [Proposition 14.3](../paper/sections/signed.tex#L130-L139) · Signed extreme estimate

**Formalized implication with outstanding hypotheses** · [Page 62](../paper/main.pdf#page=62)

[`Vacuum.Extreme.Shell.inputs`](../formalization/Vacuum/Analysis/VacuumStrip.lean), [`Vacuum.Axial.Inputs.stitch`](../formalization/Vacuum/Analysis/LaunchJet.lean), [`Vacuum.Extreme.signed_strip`](../formalization/Vacuum/Analysis/SignedStrip.lean), [`Marked.Extreme.uniform_extreme_estimate`](../formalization/Solution.lean)

The derivative equation, launch and signed estimate use a prescribed family of trajectories, coefficient gaps and commutator bounds. These have to be supplied uniformly for the repaired metrics all the way through the core transition.

### [Proposition 14.4](../paper/sections/signed.tex#L389-L411) · Strong junction

**Formalized implication with outstanding hypotheses** · [Page 65](../paper/main.pdf#page=65)

[`Vacuum.Geometry.Lorentz.crossing_vacuum`](../formalization/Vacuum/Geometry/WeakCurvature.lean), [`Marked.Geometry.Lorentz.vacuum_junction`](../formalization/Solution.lean)

The distributional curvature calculation uses matching first metric jets and integrable second derivatives. These hypotheses and the strong convergence statements still have to follow from evolution. Agreement of the corrected middle component alone is insufficient.

### [Proposition 14.5](../paper/sections/signed.tex#L509-L530) · Moving affine cuts

**Formalized implication with outstanding hypotheses** · [Page 66](../paper/main.pdf#page=66)

[`Vacuum.Flow.Optical.cone_profiles`](../formalization/Vacuum/Vertex/Optics.lean), [`Vacuum.Band.finite_optics`](../formalization/Vacuum/Splice/Finite.lean), [`Vacuum.Band.GraphLimit.weak`](../formalization/Vacuum/Band/Weak.lean)

Uniform chart bounds, front control, realization and a reference scalar constraint give strong chart and affine conclusions. Identifying them with the intrinsic product derivatives on the actual emitted sky requires the atlas and the metric estimates of the proposed construction.

### [Remark 14.6](../paper/sections/signed.tex#L663-L683) · The marking and the order of choices

**Definition, assumption or explanatory remark** · [Page 67](../paper/main.pdf#page=67)

[`Vacuum.Optical.Data.dist_mark`](../formalization/Vacuum/Optical/Marked.lean)

The formal distance is defined for compactified ray families. The smooth change of vertex frame, the transformation of the full mixed derivative norms and the parameter choices are separate arguments.

## Section 16

### [Proposition 16.1](../paper/sections/future.tex#L194-L240) · Conformal slab

**Partially formalized argument** · [Page 71](../paper/main.pdf#page=71)

[`Vacuum.Repair.LocalWave.Equation.launch`](../formalization/Vacuum/Repair/WaveWindow.lean), [`Vacuum.Repair.LocalWave.Equation.classical`](../formalization/Vacuum/Repair/LocalBackground.lean), [`Vacuum.Repair.LocalWave.Quasi.Localized.finite`](../formalization/Vacuum/Repair/VariableExistence.lean)

The finite-time and wave existence results still require their application to the reduced conformal equations. Construct the compatible axis data, verify the localized background and budgets, propagate the constraints and recover the physical slab.

### [Lemma 16.2](../paper/sections/future.tex#L437-L443) · Transverse data at the corner

**Outstanding proof obligation** · [Page 73](../paper/main.pdf#page=73)

No mapped declaration.

The differentiated characteristic constraints in the rescaled gauge, their normalization and the order-thirty bounds at the corner are unformalized.

### [Lemma 16.3](../paper/sections/future.tex#L543-L551) · Control in the outer collar

**Outstanding proof obligation** · [Page 74](../paper/main.pdf#page=74)

No mapped declaration.

The fixed-width outer collar, continuation and order-twenty-six bounds require the actual conformal evolution.

### [Lemma 16.4](../paper/sections/future.tex#L704-L708) · Weighted curvature estimate

**Outstanding proof obligation** · [Page 75](../paper/main.pdf#page=75)

No mapped declaration.

The shifted conformal characteristic flux with its two traces is distinct from the physical vacuum shell current in the earlier chapter.

### [Lemma 16.5](../paper/sections/future.tex#L921-L925) · Improvement of the geometric bounds

**Outstanding proof obligation** · [Page 77](../paper/main.pdf#page=77)

No mapped declaration.

The Schouten, curvature, lapse, frame and gauge recovery with all commuted regularity and bootstrap constants is missing.

## Section 17

### [Lemma 17.1](../paper/sections/future.tex#L1734-L1742) · Spacelike ball

**Outstanding proof obligation** · [Page 85](../paper/main.pdf#page=85)

No mapped declaration.

Construction and uniform spacelikeness of the ball from the conformal solution have no formal counterpart.

### [Proposition 17.2](../paper/sections/future.tex#L1801-L1808) · A complete future from the spacelike ball

**Partially formalized argument** · [Page 85](../paper/main.pdf#page=85)

[`Vacuum.Global.Cylinder.Reduced.LocalComparison.nc`](../formalization/Vacuum/Global/CylinderAtlas.lean), [`Vacuum.Global.Cylinder.Reduced.LocalComparison.comparison`](../formalization/Vacuum/Global/PositiveCylinder.lean), [`Vacuum.Cylinder.profile_energy`](../formalization/Vacuum/Cylinder/EnergyLimit.lean), [`Vacuum.Cylinder.System.unit_exists`](../formalization/Vacuum/Cylinder/UnitEnergy.lean), [`Vacuum.Cylinder.System.chart_launch`](../formalization/Vacuum/Cylinder/ChartLaunch.lean)

Local smooth existence for nonautonomous symmetric systems now propagates order m ≥ 7 in each box. Verify and assemble the reduced conformal system, check the input order, construct physical comparison and prove the endpoint statement on the actual solution.

### [Theorem 17.3](../paper/sections/future.tex#L2233-L2241) · The joined future of a smooth repair

**Partially formalized argument** · [Page 89](../paper/main.pdf#page=89)

[`Vacuum.Global.PhysicalAtlas.Joined.nc`](../formalization/Vacuum/Global/JoinedFuture.lean), [`Vacuum.Global.PhysicalAtlas.Joined.end_complete`](../formalization/Vacuum/Global/JoinedFuture.lean)

For specified joins, slab coverage and launch patches the atlas proof gives all-interior completeness and complete inward lengths. The actual complete development, global hyperbolicity and marked boundary conditions must still be constructed.

### [Proposition 17.4](../paper/sections/future.tex#L2414-L2419) · Extension maximality of the smooth development

**Partially formalized argument** · [Page 91](../paper/main.pdf#page=91)

[`Vacuum.Global.PhysicalAtlas.Joined.maximal`](../formalization/Vacuum/Global/JoinedFuture.lean)

The exit proof needs all-null completeness. Transfer between the smooth joined solution and the allowed extensions, including all boundary and regularity requirements, remains to be verified.

## Section 18

### [Proposition 18.1](../paper/sections/incomplete.tex#L27-L33) · The development with bounded inward null lengths

**Partially formalized argument** · [Page 92](../paper/main.pdf#page=92)

[`Vacuum.Global.Ambient.OpticalTail.incomplete`](../formalization/Vacuum/Global/ReferenceEnd.lean), [`Vacuum.Global.incompleteEnd_of_clock_maximum`](../formalization/Vacuum/Global/EndLength.lean)

The length estimate uses an optical tail and affine clock control. Obtaining the reference development with those properties, compact past and global hyperbolicity is open.

### [Lemma 18.2](../paper/sections/incomplete.tex#L209-L226) · Flatness at a homothetic end

**Partially formalized argument** · [Page 94](../paper/main.pdf#page=94)

[`Vacuum.Global.Ambient.CentreScaling.small`](../formalization/Vacuum/Global/CentreScaling.lean), [`Vacuum.Global.Ambient.CentreScaling.flat`](../formalization/Vacuum/Global/CentreObstruction.lean)

The limiting parallel frame argument is checked with explicit coordinate contractions. Extraction of those data from the reference and a hypothetical extension is not part of the abstract estimate.

### [Corollary 18.3](../paper/sections/incomplete.tex#L308-L311) · No regular endpoint of the centre

**Partially formalized argument** · [Page 95](../paper/main.pdf#page=95)

[`Vacuum.Global.Ambient.CentreScaling.no_endpoint`](../formalization/Vacuum/Global/CentreObstruction.lean)

The nonflatness witness and scaling must be realized by the specified homogeneous solution.

### [Lemma 18.4](../paper/sections/incomplete.tex#L366-L385) · Finite timelike approach to a conformal boundary

**Partially formalized argument** · [Page 95](../paper/main.pdf#page=95)

[`Vacuum.Global.Ambient.IsometricImage.outer_barrier`](../formalization/Vacuum/Global/ConformalBarrier.lean)

The compactified timelike barrier uses specified coordinates, conformal estimates and a regular arc. The actual exterior must satisfy these hypotheses.

### [Proposition 18.5](../paper/sections/incomplete.tex#L414-L417) · Extension maximality of the reference

**Formalized implication with outstanding hypotheses** · [Page 96](../paper/main.pdf#page=96)

[`Vacuum.Global.Ambient.HomogeneousFront.maximal`](../formalization/Vacuum/Global/HomogeneousFront.lean), [`Vacuum.Global.Ambient.ScaledRegions.maximal`](../formalization/Vacuum/Global/ReferenceMaximal.lean)

The exit alternatives are verified for specified geometric regions. The reference geometry must supply all of them.

### [Proposition 18.6](../paper/sections/incomplete.tex#L552-L574) · Comparison over the common earlier region

**Partially formalized argument** · [Page 97](../paper/main.pdf#page=97)

[`Vacuum.Global.Restart.spacelike`](../formalization/Vacuum/Global/SpacelikeRestart.lean), [`Vacuum.Global.PhysicalAtlas.NC.disk`](../formalization/Vacuum/Global/DiskForms.lean)

A spacelike restart is available locally. The reference is incomplete and cannot be used as a null-complete comparison target. Its regular later domain and coverage argument are separate.

## Section A

### [Lemma A.1](../paper/sections/corner.tex#L79-L100) · Transport on the incoming cone

**Outstanding proof obligation** · [Page 100](../paper/main.pdf#page=100)

No mapped declaration.

Transport of all incoming trace fields with these gauge constants has no verified counterpart. Individual Sachs and frame identities do not suffice.

## Section B

### [Lemma B.1](../paper/sections/corner.tex#L653-L678) · Damping at a fixed nonzero amplitude

**Partially formalized argument** · [Page 106](../paper/main.pdf#page=106)

[`Vacuum.Axial.uniform_distortion`](../formalization/Vacuum/Analysis/AxialGrowth.lean), [`Vacuum.Exterior.Front.generator_eq`](../formalization/Vacuum/Exterior/Generator.lean), [`Vacuum.Exterior.Front.metric_generator`](../formalization/Vacuum/Exterior/Generator.lean), [`Vacuum.Exterior.Forward.Travel.intertwine`](../formalization/Vacuum/Exterior/Propagator.lean), [`Vacuum.Exterior.Front.metric_action`](../formalization/Vacuum/Exterior/TensorAction.lean), [`Vacuum.Exterior.Front.transport_bound`](../formalization/Vacuum/Exterior/MetricDecay.lean), [`Vacuum.Exterior.Forward.JetsStep.estimate`](../formalization/Vacuum/Exterior/PullbackOrder.lean), [`Vacuum.Exterior.Forward.Travel.exponential`](../formalization/Vacuum/Exterior/LongTime.lean), [`Vacuum.Exterior.Front.angular_decay`](../formalization/Vacuum/Exterior/TensorJets.lean), [`Vacuum.Exterior.Front.side_decay`](../formalization/Vacuum/Exterior/StationaryShear.lean), [`Vacuum.Exterior.Change.Atlas.decay`](../formalization/Vacuum/Exterior/GluedDecay.lean), [`Vacuum.Exterior.Change.Glue.evolve`](../formalization/Vacuum/Exterior/SkyCharts.lean)

The fixed-amplitude decay estimate holds for the full jet on compact subsets of both pole charts, uniformly on the angular unit ball of tensors that agree on the overlap. Derive the profile, damping and finite-order bounds from the seed and verify the intrinsic norm conversion.

## Section C

### [Proposition C.1](../paper/sections/exterior.tex#L25-L44) · Spatial estimates through finite order

**Outstanding proof obligation** · [Page 108](../paper/main.pdf#page=108)

No mapped declaration.

Uniform characteristic estimates through the requested finite order, including the singular lower corner and the translated spatial face, are open.

### [Lemma C.2](../paper/sections/exterior.tex#L266-L279) · Transport of the screen connections

**Outstanding proof obligation** · [Page 110](../paper/main.pdf#page=110)

No mapped declaration.

The angular screen connection, its bundle curvature and the commuted transport in the particular characteristic gauge remain to be identified.

### [Lemma C.3](../paper/sections/exterior.tex#L532-L543) · Consistency of the subtractions

**Outstanding proof obligation** · [Page 113](../paper/main.pdf#page=113)

No mapped declaration.

The model subtractions and their consistency with the equations of the fixed bundle are not yet formalized.

### [Lemma C.4](../paper/sections/exterior.tex#L1050-L1069) · Mixed derivatives

**Outstanding proof obligation** · [Page 118](../paper/main.pdf#page=118)

No mapped declaration.

The coupled hierarchy commuting both characteristic directions, including the derivative count, remains.

## Section D

### [Proposition D.1](../paper/sections/exterior.tex#L1303-L1321) · The constant forcing is determined by the match

**Outstanding proof obligation** · [Page 120](../paper/main.pdf#page=120)

No mapped declaration.

The constraint determination of the constant forcing for the matched data is open.

### [Lemma D.2](../paper/sections/exterior.tex#L1534-L1539) · Regular wedge

**Outstanding proof obligation** · [Page 122](../paper/main.pdf#page=122)

No mapped declaration.

The localized regular wedge estimate and constants are missing.

## Section E

### [Proposition E.1](../paper/sections/exterior.tex#L1652-L1675) · Rectangle uniqueness

**Outstanding proof obligation** · [Page 124](../paper/main.pdf#page=124)

No mapped declaration.

The difference system and uniqueness for rectangles with the stated boundary regularity are missing. Regular spacelike comparison cannot replace this argument.

## Section F

### [Theorem F.1](../paper/sections/exterior.tex#L1961-L1971) · Bounded-shear exterior

**Partially formalized argument** · [Page 127](../paper/main.pdf#page=127)

[`Vacuum.Exterior.Sheet.Regime.exists_cut`](../formalization/Vacuum/Exterior/AxisODE.lean), [`Vacuum.Exterior.Sheet.Equations.unique`](../formalization/Vacuum/Exterior/AxisUnique.lean), [`Vacuum.Exterior.Sheet.Clock.solve`](../formalization/Vacuum/Exterior/AffineClock.lean), [`Vacuum.Exterior.Sheet.Clock.SmallProfile.regime`](../formalization/Vacuum/Exterior/FrozenRay.lean), [`Vacuum.Exterior.Sheet.Clock.SmallProfile.metric_equation`](../formalization/Vacuum/Exterior/FrozenRay.lean), [`Vacuum.Exterior.Sheet.Clock.SmallProfile.focusing`](../formalization/Vacuum/Exterior/FrozenRay.lean), [`Vacuum.Exterior.Sheet.Clock.physical_reading`](../formalization/Vacuum/Exterior/RecoverAxis.lean), [`Vacuum.Exterior.Front.solve_frozen`](../formalization/Vacuum/Exterior/FrozenSolution.lean), [`Vacuum.Exterior.Front.terminal_jets`](../formalization/Vacuum/Exterior/TensorJets.lean), [`Vacuum.Exterior.Front.outgoing`](../formalization/Vacuum/Exterior/Outgoing.lean), [`Vacuum.Exterior.Front.source_algebra`](../formalization/Vacuum/Exterior/ShearSource.lean), [`Vacuum.Exterior.Forward.Travel.invert`](../formalization/Vacuum/Exterior/StationaryInverse.lean), [`Vacuum.Exterior.Front.construct_shear`](../formalization/Vacuum/Exterior/StationaryShear.lean), [`Vacuum.Exterior.Change.Atlas.stationary_equation`](../formalization/Vacuum/Exterior/GlobalInverse.lean), [`Vacuum.Exterior.Change.Atlas.inverse_smooth`](../formalization/Vacuum/Exterior/GlobalInverse.lean), [`Vacuum.Exterior.Change.Atlas.inverse_pulls`](../formalization/Vacuum/Exterior/GlobalInverse.lean), [`Vacuum.Exterior.Change.Atlas.terminal_rate`](../formalization/Vacuum/Exterior/SelectedShear.lean), [`Vacuum.Exterior.Change.Atlas.outgoing_pair`](../formalization/Vacuum/Exterior/OutgoingAtlas.lean), [`Vacuum.Exterior.Latitude.Frame.supplied_cut`](../formalization/Vacuum/Exterior/TracePositive.lean), [`Vacuum.Exterior.Latitude.Slice.velocity`](../formalization/Vacuum/Exterior/TraceInput.lean), [`Vacuum.Exterior.Latitude.Velocity.round_div`](../formalization/Vacuum/Exterior/IsothermalDrift.lean), [`Vacuum.Exterior.Latitude.Defect.profile`](../formalization/Vacuum/Exterior/SeedDrift.lean), [`Vacuum.Exterior.Incoming.supplied_scalar`](../formalization/Vacuum/Exterior/ScalarAtlas.lean), [`Vacuum.Exterior.Latitude.conformal_profile`](../formalization/Vacuum/Exterior/PhysicalDamping.lean)

For supplied cuts the metric, shift and scalar constraint are recovered in every physical frame. The conformal prescription supplies the signed coefficient and velocity profile. The projected prescription, lower torsion and expansion equations, all-frame angular and conormal estimates and realization of the characteristic vacuum wedge are still required.

### [Remark F.2](../paper/sections/exterior.tex#L2127-L2150) · An alternative way to obtain local strips

**Definition, assumption or explanatory remark** · [Page 128](../paper/main.pdf#page=128)

No mapped declaration.

This optional strip theorem of Luk and Rodnianski has not been formalized.

### [Lemma F.3](../paper/sections/exterior.tex#L2429-L2435) · Continuation on a temporal sublevel

**Outstanding proof obligation** · [Page 131](../paper/main.pdf#page=131)

No mapped declaration.

Continuation on a temporal sublevel with ordinary derivative control and overlap of the smooth approximations is missing.

## Section G

### [Assumption G.1](../paper/sections/supplied.tex#L12-L21) · The first supplied prescription

**Definition, assumption or explanatory remark** · [Page 134](../paper/main.pdf#page=134)

[`Vacuum.Instability.Options.supplied`](../formalization/Vacuum/Instability/Trials.lean), [`Vacuum.Exterior.Latitude.Slice.trace`](../formalization/Vacuum/Exterior/TraceInput.lean), [`Vacuum.Exterior.Latitude.Slice.moving`](../formalization/Vacuum/Exterior/TraceJets.lean), [`Vacuum.Exterior.Latitude.twist_strain`](../formalization/Vacuum/Exterior/TwistStrain.lean), [`Vacuum.Exterior.Latitude.twist_curl`](../formalization/Vacuum/Exterior/TwistCurl.lean)

The trace loses one derivative, retaining the incoming constant on the two closed disks. The seed curl and shear square are checked in the physical coordinates. Verify the projected equations, coordinate changes and remaining loss and regularity budgets in the constructed solutions.

### [Lemma G.2](../paper/sections/supplied.tex#L238-L242) · Transfer to the actual vertex directions

**Outstanding proof obligation** · [Page 136](../paper/main.pdf#page=136)

No mapped declaration.

The change between the given boundary labels and the marked emission angles still needs the geometric trace estimates.

## Section H

### [Proposition H.1](../paper/sections/supplied.tex#L336-L368) · Shell bounds in the parallel frame

**Partially formalized argument** · [Page 137](../paper/main.pdf#page=137)

[`Vacuum.Geometry.Spin.FrameAt.bianchi_pairs`](../formalization/Vacuum/Geometry/SpinBianchi.lean)

The curvature identities hold at classical points. The construction and all conormal estimates of the indicated parallel frame on a supplied interior are separate.

### [Lemma H.2](../paper/sections/supplied.tex#L745-L752) · The trace of the corrected curvature

**Outstanding proof obligation** · [Page 141](../paper/main.pdf#page=141)

No mapped declaration.

The corrected middle trace and the regular incoming components with the stated orders are not established for a supplied metric in Lean.

## Section I

### [Proposition I.1](../paper/sections/supplied.tex#L887-L902) · Regularity through the timelike axis

**Outstanding proof obligation** · [Page 142](../paper/main.pdf#page=142)

No mapped declaration.

The construction and elliptic regularity of the Cartesian wave chart through the regular axis are missing.

## Section J

### [Proposition J.1](../paper/sections/supplied.tex#L1103-L1117) · Regularity of the junction

**Partially formalized argument** · [Page 144](../paper/main.pdf#page=144)

[`Vacuum.Geometry.Lorentz.crossing_vacuum`](../formalization/Vacuum/Geometry/WeakCurvature.lean)

A verified junction test starts with matched jets and normal integrability. Derivation of these data from the two geometric sides and the change of optical variable is open.

## Section K

### [Lemma K.1](../paper/sections/prescriptions.tex#L80-L98) · Solution of the boundary equations

**Outstanding proof obligation** · [Page 148](../paper/main.pdf#page=148)

No mapped declaration.

The nonlinear elliptic system on the sphere, including its gauge constraints and full Sobolev reserve, is missing.

## Section L

### [Lemma L.1](../paper/sections/prescriptions.tex#L438-L455) · Interior and emission

**Partially formalized argument** · [Page 152](../paper/main.pdf#page=152)

[`Vacuum.Flow.Optical.crossing_band`](../formalization/Vacuum/Flow/CrossingBand.lean), [`Vacuum.Cap.compact`](../formalization/Vacuum/Cap/Atlas.lean), [`Vacuum.Cap.VectorLimit.isometry`](../formalization/Vacuum/Cap/Transitions.lean)

The local flow is constructed once the field and launch and chart hypotheses are available. Producing a homogeneous regular cap, its marking and global embedded rays is a separate problem.

## Section M

### [Lemma M.1](../paper/sections/prescriptions.tex#L1352-L1372) · Angular regularity of the homogeneous solution

**Partially formalized argument** · [Page 161](../paper/main.pdf#page=161)

[`Vacuum.Geometry.Spin.Spherical.Round.angular_signed`](../formalization/Vacuum/Geometry/AngularSigned.lean)

This two-chart result concerns part of the shell calculation. It does not carry out the stationary induction, rotation regularization or trace verification on the entire trial family.

## Section N

### [Lemma N.1](../paper/sections/prescriptions.tex#L2350-L2366) · Expansion and direction of the emitted rays

**Partially formalized argument** · [Page 171](../paper/main.pdf#page=171)

[`Vacuum.Fixed.cutoff_solutions`](../formalization/Vacuum/Fixed/LabelSolutions.lean)

The fixed-point implication requires estimates on the measured trial cuts. Construction of the direction map from the emitted expansion with every required angular order remains.

### [Lemma N.2](../paper/sections/prescriptions.tex#L3276-L3289) · Propagation of an optical graph

**Outstanding proof obligation** · [Page 180](../paper/main.pdf#page=180)

No mapped declaration.

The global propagation and derivative estimates on the angular graph over an unbounded logarithmic interval are unformalized.

## Section P

### [Proposition P.1](../paper/sections/matching.tex#L170-L178) · Choice of the free extension

**Outstanding proof obligation** · [Page 196](../paper/main.pdf#page=196)

No mapped declaration.

The Banach-space implicit solve, positive clock, overlap and round tail of the controlled continuation have no Lean construction.

### [Lemma P.2](../paper/sections/matching.tex#L406-L414) · Equality in marked affine coordinates

**Outstanding proof obligation** · [Page 198](../paper/main.pdf#page=198)

No mapped declaration.

The equality from identical shifted inputs must be proved in the original and marked gauges. The comparison of two global characteristic products is not formalized.

### [Lemma P.3](../paper/sections/matching.tex#L433-L440) · Past endpoints in product coordinates

**Outstanding proof obligation** · [Page 198](../paper/main.pdf#page=198)

No mapped declaration.

Endpoint classification in the actual product coordinates requires a proof in addition to the abstract causal comparison lemmas.

## Section Q

### [Proposition Q.1](../paper/sections/matching.tex#L633-L645) · Agreement on the retained wedge

**Outstanding proof obligation** · [Page 200](../paper/main.pdf#page=200)

No mapped declaration.

Identification on the wedge requires characteristic equality and a gauge transformation with the stated regularity.

### [Proposition Q.2](../paper/sections/matching.tex#L755-L761) · The optical product from the common wedge

**Outstanding proof obligation** · [Page 201](../paper/main.pdf#page=201)

No mapped declaration.

Existence of the full product, optical clock range and generator coverage for the actual reference are open.

## Section R

### [Proposition R.1](../paper/sections/product.tex#L6-L22) · The specified optical exterior

**Outstanding proof obligation** · [Page 203](../paper/main.pdf#page=203)

No mapped declaration.

The common product gauge, inverse and rectangle uniqueness needed for comparison are missing.

### [Proposition R.2](../paper/sections/product.tex#L121-L129) · Finite order on the open exterior

**Outstanding proof obligation** · [Page 204](../paper/main.pdf#page=204)

No mapped declaration.

Higher finite regularity on arbitrary positive rectangles and propagation of the unweighted orders are missing.

### [Proposition R.3](../paper/sections/product.tex#L363-L376) · The square integral at the cut

**Formalized implication with outstanding hypotheses** · [Page 207](../paper/main.pdf#page=207)

[`Vacuum.Rough.marked_separation`](../formalization/Vacuum/Rough/Separation.lean), [`Vacuum.Rough.marked_separation_of_shear`](../formalization/Vacuum/Rough/Separation.lean), [`Vacuum.Optical.Convergence.blowup`](../formalization/Vacuum/Rough/Optical.lean)

A local angular excitation and a quantified approximation of the actual outgoing field by the frozen field are required. The coefficient, measure transfer and divergence arguments alone do not provide them.

### [Lemma R.4](../paper/sections/product.tex#L525-L537) · A magnetic curvature component at the regular vertex

**Partially formalized argument** · [Page 208](../paper/main.pdf#page=208)

[`Vacuum.Geometry.Lorentz.magnetic`](../formalization/Vacuum/Geometry/MaxwellModel.lean), [`Vacuum.Global.Ambient.nonflat_of_interior_balance`](../formalization/Vacuum/Global/InteriorFront.lean)

Nonflatness is checked under explicit interior balance and jet conditions. The nonzero axial magnetic component at the regular vertex, including its higher radial transmission, is a different assertion.

### [Lemma R.5](../paper/sections/product.tex#L755-L767) · Interior rotation isometries

**Outstanding proof obligation** · [Page 210](../paper/main.pdf#page=210)

No mapped declaration.

Constructing the family of exact rotation isometries from the original traces requires the characteristic and cap uniqueness arguments.

### [Assumption R.6](../paper/sections/product.tex#L933-L971) · Products for the marked comparison

**Definition, assumption or explanatory remark** · [Page 212](../paper/main.pdf#page=212)

[`Vacuum.Instability.Product.Admissible`](../formalization/Vacuum/Instability/Axis.lean)

The physical product models both optical clocks and the mixed regularity. The reference must actually be shown to belong to this class.

### [Theorem R.7](../paper/sections/product.tex#L973-L978) · Uniqueness among the indicated products

**Outstanding proof obligation** · [Page 212](../paper/main.pdf#page=212)

No mapped declaration.

The proof must recover the axis direction, seam and smooth gauges from the marked data, then show surjectivity. The regular comparison statements start with more identification.

## Section S

### [Proposition S.1](../paper/sections/product.tex#L1655-L1684) · Scope of the exact prescriptions

**Partially formalized argument** · [Page 218](../paper/main.pdf#page=218)

[`Vacuum.Fixed.angular_solutions`](../formalization/Vacuum/Fixed/AngularSolutions.lean), [`Vacuum.Fixed.cutoff_solutions`](../formalization/Vacuum/Fixed/LabelSolutions.lean), [`Vacuum.Fixed.AngularAudit.distinct`](../formalization/Vacuum/Checks/AngleDistinct.lean), [`Vacuum.Fixed.physical_cutoff`](../formalization/Vacuum/Fixed/HeightSolutions.lean)

For the two angular prescriptions the label estimate reduces to one measured inverse square at high order, with qualitative chart regularity, spectral, continuity and trial hypotheses. The separation test is a consistency model. Geometric realization and the full normalized tuple remain open in Lean.

### [Lemma S.2](../paper/sections/product.tex#L1782-L1790) · Incoming Hawking mass and shear

**Outstanding proof obligation** · [Page 220](../paper/main.pdf#page=220)

No mapped declaration.

The Hawking mass with both expansions and the incoming shear calculation are absent. An affine slope estimate would not compute this mass.

### [Remark S.3](../paper/sections/product.tex#L1901-L1921) · Reproducing the alternative offset

**Outstanding proof obligation** · [Page 221](../paper/main.pdf#page=221)

No mapped declaration.

This check compares a source convention with the geometric formula and requires the preceding mass calculation.

## Section T

### [Proposition T.1](../paper/sections/product.tex#L1962-L1976) · A shear component before the free extension

**Outstanding proof obligation** · [Page 221](../paper/main.pdf#page=221)

No mapped declaration.

The nonvanishing component before the free splice, the lower bound after relabelling and the obstruction for the short completion are open.

## Section U

### [Definition U.1](../paper/sections/regular.tex#L18-L35) · Regular developments

**Definition, assumption or explanatory remark** · [Page 224](../paper/main.pdf#page=224)

[`Vacuum.Global.Attachment`](../formalization/Vacuum/Global/Attachment.lean), [`Vacuum.Global.Ambient.Collared`](../formalization/Vacuum/Global/GlobalExit.lean), [`Vacuum.Global.Ambient.SymbolsC3`](../formalization/Vacuum/Global/AlignedRay.lean), [`Vacuum.Instability.Interior.indexSix`](../formalization/Vacuum/Instability/Regularity.lean), [`Vacuum.Instability.Cone.regular`](../formalization/Vacuum/Instability/Development.lean), [`Vacuum.Instability.Cone.regularMap`](../formalization/Vacuum/Instability/Development.lean)

The statement uses weak spatial and time derivatives, the slice norms through index six, extendible boundary charts and one-sided embeddings. The exact category and its consequences for comparison remain subject to review.

### [Lemma U.2](../paper/sections/regular.tex#L61-L68) · Affine reconstruction

**Outstanding proof obligation** · [Page 224](../paper/main.pdf#page=224)

No mapped declaration.

The regular characteristic hierarchy and its initial derivatives at the axis must give equality from identical affine cone metrics.

### [Remark U.3](../paper/sections/regular.tex#L167-L187) · Incoming extreme

**Outstanding proof obligation** · [Page 225](../paper/main.pdf#page=225)

No mapped declaration.

The calculation explaining why a transverse extreme is unnecessary is part of the outstanding characteristic reconstruction.

### [Lemma U.4](../paper/sections/regular.tex#L191-L201) · Local comparison

**Outstanding proof obligation** · [Page 225](../paper/main.pdf#page=225)

No mapped declaration.

The local characteristic uniqueness argument and its boundary flux and vertex control require formalization.

### [Lemma U.5](../paper/sections/regular.tex#L417-L425) · A common collar

**Partially formalized argument** · [Page 227](../paper/main.pdf#page=227)

[`Vacuum.Global.Attachment.germ`](../formalization/Vacuum/Global/CommonGerm.lean)

Local isometries agreeing with a specified attachment on germs give a common map. Obtaining them from the marked characteristic data requires local uniqueness.

### [Lemma U.6](../paper/sections/comparison.tex#L15-L22) · Spacelike restart

**Partially formalized argument** · [Page 229](../paper/main.pdf#page=229)

[`Vacuum.Global.Restart.spacelike`](../formalization/Vacuum/Global/SpacelikeRestart.lean)

The verified strict-side comparison starts with a representative on an ambient neighborhood, smoothness and a spacelike level. It gives local continuation, with this data still to be supplied in the asserted spacetime classes.

### [Lemma U.7](../paper/sections/comparison.tex#L64-L73) · Comparison from an open past set

**Partially formalized argument** · [Page 229](../paper/main.pdf#page=229)

[`Vacuum.Global.PhysicalAtlas.NC.disk`](../formalization/Vacuum/Global/DiskForms.lean), [`Vacuum.Global.Ambient.PastBridge.forms`](../formalization/Vacuum/Global/DiskForms.lean)

These are local and bridge steps for the null-complete target. The full regular past-set comparison with matching fundamental forms and the indicated global hypotheses has no exact counterpart.

### [Theorem U.8](../paper/sections/comparison.tex#L261-L265) · Universality in the regular class

**Formalized implication with outstanding hypotheses** · [Page 231](../paper/main.pdf#page=231)

[`Vacuum.Global.PhysicalAtlas.Joined.collar`](../formalization/Vacuum/Global/CommonGerm.lean), [`Vacuum.Global.PhysicalAtlas.Joined.marked`](../formalization/Vacuum/Global/MarkedComparison.lean), [`Vacuum.Global.PhysicalAtlas.Joined.pointwise`](../formalization/Vacuum/Global/PointwiseComparison.lean), [`Vacuum.Global.Ambient.FirstImage.upgrade`](../formalization/Vacuum/Global/FirstImage.lean), [`Vacuum.Global.PhysicalAtlas.Joined.synchronous`](../formalization/Vacuum/Global/ConeComparison.lean)

The latest comparison constructs the germ from agreement of the synchronous spatial metrics. Equality of affine data has to imply that agreement. Every admissible competitor must meet the chart, past and order conditions.
