module

public import Vacuum.Exterior.TraceCover
public import Vacuum.Instability.Trials

/-!
Angular regularity of the physical trace from the measured interior
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Latitude
open Axial Fixed Meridian Rotation
open Vacuum.Instability

namespace Slice
variable {I : InteriorInput} {n : ℕ} {p ε m : ℝ} {b : Losses}
open Forward.Travel

theorem slices (h : I.classicallyVacuum) (hi : I.incoming n p ε m) :
    ∀ᶠ v in 𝓝[<] (0:ℝ), pull (values I.A (-1) v) (values I.A (-1) v) id ∧
      ∀ j, cn n m (I.metricError (pole j) v) ∧ cn n m (I.b (pole j) v) := by
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ)/2 < 0)] with v hv
  refine ⟨(h.2.2.1 _ _ (by linarith [hv.1]) hv.2).1,fun j => ?_⟩
  have ht := hi (-v) ⟨neg_pos.mpr hv.2,by linarith [hv.1]⟩ j
  rw [neg_neg] at ht
  exact ⟨ht.2.2.2.1,ht.2.2.2.2.1⟩

theorem control_b (h : I.classicallyVacuum) (hi : I.incoming n p ε m) (j : Bool) :
    control (𝓝[<] (0:ℝ)) (I.b (pole j)) n :=
  cover (f := fun v k => I.b (pole k) v) (fun _ hy => vector_smooth hy n)
    ((slices h hi).mono fun _ hv => ⟨vector_law hv.1,fun k => (hv.2 k).2⟩) j

theorem control_g (h : I.classicallyVacuum) (hi : I.incoming n p ε m) (j : Bool) :
    control (𝓝[<] (0:ℝ)) (I.metricError (pole j)) n :=
  cover (f := fun v k => I.metricError (pole k) v) (fun _ hy => Change.matrix_smooth hy n)
    ((slices h hi).mono fun _ hv => ⟨metric_law hv.1 _,fun k => (hv.2 k).1⟩) j

theorem tends (h : I.classicallyVacuum) (o : Sky) (y : Label) :
    Tendsto (fun v => I.metricError o v y) (𝓝[<] (0:ℝ))
      (𝓝 (I.trace.g o y - Instability.round y)) := by
  have ht : Tendsto (fun v : ℝ => (1+v)^2) (𝓝[<] (0:ℝ)) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Iio (0:ℝ))))).pow 2
  simpa only [one_smul,InteriorInput.metricError] using! (h.2.2.2 o y).1.sub (ht.smul
    (tendsto_const_nhds (x := Instability.round y)))

theorem inherited {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → Label → E} {g : Label → E} (hc : control (𝓝[<] (0:ℝ)) f (n+1))
    (ht : ∀ y, Tendsto (fun v => f v y) (𝓝[<] (0:ℝ)) (𝓝 (g y)))
    (hd : ∀ᶠ v in 𝓝[<] (0:ℝ), cn (n+1) m (f v)) :
    ContDiff ℝ n g ∧ cn n m g := by
  have hr := regular hc ht
  refine ⟨hr,fun y hy => ⟨hr.contDiffAt,fun k hk => ?_⟩⟩
  exact retain hc ht (C := m) (K := disk) (hd.mono fun i hi j hj z hz =>
    (hi _ hz).2 _ (by omega)) k hk y hy

/-- The original constant survives on both closed disks. One derivative
is spent in passing from the open sheets to the trace. -/
theorem trace (h : I.classicallyVacuum) (hi : I.incoming (n+1) p ε m) (j : Bool) :
    ContDiff ℝ n (I.trace.g (pole j)) ∧
      cn n m (I.trace.g (pole j) - Instability.round) ∧
      ContDiff ℝ n (I.trace.b (pole j)) ∧ cn n m (I.trace.b (pole j)) := by
  obtain ⟨hg,hg'⟩ := inherited (control_g h hi j)
    (g := I.trace.g (pole j) - Instability.round) (tends h _)
    ((slices h hi).mono fun v hv => (hv.2 j).1)
  refine ⟨?_,hg',inherited (control_b h hi j)
    (fun y => (h.2.2.2 _ y).2) ((slices h hi).mono fun _ hv => (hv.2 j).2)⟩
  simpa only [Pi.sub_apply,sub_add_cancel] using! hg.add (round_smooth _)


variable {O : Orders} {J : Options O} {i : Prescription}
  {F : Sky ≃ₜ Sky} {C εSR : ℝ}

theorem levels (J : Options O) : 3 ≤ J.K ∧ J.K + 1 ≤ J.usable := by
  obtain ⟨ha,hb⟩ := J.reserve
  simp only [Options.usable]
  omega

theorem supplied (h : J.supplied i I F C εSR) (j : Bool) :
    ContDiff ℝ J.K (I.trace.g (pole j)) ∧
      cn J.K (C*(J.S.d*εSR)) (I.trace.g (pole j) - Instability.round) ∧
      ContDiff ℝ J.K (I.trace.b (pole j)) ∧
      cn J.K (C*(J.S.d*εSR)) (I.trace.b (pole j)) := by
  obtain ⟨_,_,hm⟩ := h.1
  exact trace hm.1 (hm.2.2.2 _ (levels J).2).1 j

/-- The two exact prescriptions and both supplied variants use the
same physical coordinates before the optional change of marking. -/
theorem velocity (h : J.supplied i I F C εSR) :
    ∃ V, Velocity V ∧ I.trace.b north = drift 1 V ∧ I.trace.b south = drift (-1) V ∧
      ∀ q X, I.trace.represents q X → ∀ x, |x| < 1 →
        P V x = -X.P (-x) ∧ (V x).h = X.b (-x) := by
  obtain ⟨_,_,hm⟩ := h.1
  obtain ⟨q,X,hx⟩ := h.2.1
  have hc (j : Bool) : ContDiff ℝ 3 (I.trace.b (pole j)) :=
    (supplied h j).2.2.1.of_le (by exact_mod_cast (levels J).1)
  obtain ⟨V,hv,hn,hs,he⟩ := physical (trace_pull hm.1) hx (hc true) (hc false)
  refine ⟨V,hv,hn,hs,fun q' X' hx' x ha => ?_⟩
  have ht : -x ∈ Zonal.strip := abs_lt.mp (by rwa [abs_neg])
  have hb := (hx _ ht 0).2.2.2.symm.trans (hx' _ ht 0).2.2.2
  have hr := Zonal.radius_pos ht
  have hs' : 0 < Real.sqrt ((1 + -x)/(1 - -x)) := Real.sqrt_pos.mpr
    (div_pos (by linarith [ht.1]) (by linarith [ht.2]))
  have h₁ := congrFun hb 0
  have h₂ := congrFun hb 1
  simp [longitude,rotate] at h₁ h₂
  rw [(he x ha).1,(he x ha).2]
  rw [sub_neg_eq_add] at hs'
  exact ⟨congrArg Neg.neg (h₁.resolve_right (not_or.mpr ⟨hr.ne',hs'.ne'⟩)),
    h₂.resolve_right hs'.ne'⟩

end Slice
end Latitude
end Vacuum.Exterior
