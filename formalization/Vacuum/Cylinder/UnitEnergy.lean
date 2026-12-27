module

public import Vacuum.Cylinder.LocalRecovery

/-!
# Separating the energy of the perturbation from the coordinate fields
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System

variable {ι : Type} [Fintype ι] {m : ℕ} {p d : Event} {ℓ a r t T : ℝ}
  {S : System ι} {H : S.valid p r} {U : Wave.Field ι}

theorem size_scale {R : ℝ} (h : Slice R U) (m : ℕ) (a : ℝ) :
    size m (a • U) = |a| * size m U := by
  apply (sq_eq_sq₀ (size_nonneg _ _) (mul_nonneg (abs_nonneg _) (size_nonneg _ _))).mp
  rw [mul_pow,sq_abs,size_sq,size_sq]
  unfold energy wordEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,jet_smul_smooth (h.smooth i),square_smul]

def body (V : Wave.Field (Bundle ι)) : Wave.Field ι := fun i => V (.inl i)

theorem body_size (V : Wave.Field (Bundle ι)) (m : ℕ) :
    size m (body V) ≤ size m V := by
  let D : Wave.Field Extra := fun i => V (.inr i)
  have he : energy m V = energy m (body V) + energy m D := by
    have hh : Sum.elim (body V) D = V := funext fun i => by cases i <;> rfl
    exact (congrArg (energy m) hh.symm).trans (energy_sum m (body V) D)
  unfold size
  rw [he]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (energy_nonneg _ _))

omit [Fintype ι] in
theorem body_slice {V : Wave.Field (Bundle ι)} {R : ℝ} (h : Slice R V) :
    Slice R (body V) := ⟨fun i => h.smooth (.inl i),fun i => h.outside (.inl i)⟩

theorem read_bound {V : Wave.Field (Bundle ι)} {R : ℝ} (h : Slice R V) (m : ℕ) (a : ℝ) :
    size m (read a V) ≤ |a| * size m V := by
  change size m (a • body V) ≤ _
  rw [size_scale (body_slice h) m a]
  exact mul_le_mul_of_nonneg_left (body_size _ _) (abs_nonneg _)

theorem threshold (H : S.valid p r) (hm : 7 ≤ m) (ht : 0 < T) :
    ∃ b > (0:ℝ), ∀ d : Event, ‖d‖ ≤ b → ∀ ℓ a : ℝ, |ℓ| ≤ b → |a| ≤ b →
    ∀ U, Slice 4 U → size m U ≤ b → Starts H m U d ℓ a T := by
  obtain ⟨C,hC,h⟩ := label_bound m
  let b := H.law.smallness m 4 T / (1+C)
  have hb : 0 < b := div_pos (H.law.smallness_pos ..) (by positivity)
  refine ⟨b,hb,fun d hd ℓ a hℓ ha U hU hs =>
    ⟨hm,by norm_num,ht,initial_slice hU,?_⟩⟩
  refine (initial_bound _ _).trans ((add_le_add hs (h b hb.le d hd _ _ hℓ ha)).trans_eq ?_)
  rw [← one_add_mul]
  exact mul_div_cancel₀ _ (by positivity)


structure UnitSolution (S : System ι) (m : ℕ) (q : Event) (ℓ T M : ℝ)
    (U : Wave.Field ι) (W : ℝ → Wave.Field ι) : Prop where
  init : W 0 = U
  smooth : ∀ i (z : Event), z ∈ slab T →
    ContDiffAt ℝ ∞ (fun y : Event => W y.1 i y.2) z
  closed : ∀ t, |t| ≤ T → Slice 4 (W t) ∧ size m (W t) ≤ M
  solve : ∀ t, |t| < T → ∀ i x, ‖x‖ ≤ 2 →
    HasDerivAt (fun s => W s i x)
      (S.unitRhs (atEvent q 0 ℓ t x) ℓ (W t) i x) t

theorem atEvent_add (p d : Event) (ℓ t : ℝ) (x : Space) :
    atEvent (p+d) 0 ℓ t x = atEvent p d ℓ t x := by
  simp [atEvent,add_assoc]
  rfl

theorem output (P : Starts H m U d ℓ a T) :
    UnitSolution S m (p+d) ℓ T
      (|a| * (H.law.factor m 4 1 T * H.law.smallness m 4 T)) (a • U)
      (fun t => read a (trajectory H U d ℓ a T t)) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold trajectory
    rw [P.profile_initial]
    rfl
  · exact fun i z hz => (P.smooth (.inl i) [] z hz).const_smul a
  · intro t ht
    have h := P.profile_slice ht
    have hb := profile_energy P ht
    exact ⟨(body_slice h).smul _,(read_bound h m a).trans (mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left P.small (H.law.factor_positive ..).le))
      (abs_nonneg _))⟩
  intro t ht i x hx
  rw [atEvent_add]
  exact unit_equation P hx ht i

/-- The chart data are in unit coordinates. The spatial energy at
order m is propagated at the same order. The scale ℓ and the size
of the box can be chosen independently of the data. -/
theorem unit_exists (S : System ι) (hp : S.localAt p) (hm : 7 ≤ m) (ht : 0 < T) :
    ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∀ q : Event, ‖q-p‖ ≤ b → ∀ ℓ : ℝ, |ℓ| ≤ b →
    ∀ ε > (0:ℝ), ε ≤ b^2 → ∀ U, Slice 4 U → size m U ≤ ε →
    ∃ W, UnitSolution S m q ℓ T (C*ε) U W := by
  obtain ⟨r,H⟩ := hp.valid_radius
  obtain ⟨b,hb,h⟩ := threshold H hm ht
  let M := H.law.factor m 4 1 T * H.law.smallness m 4 T
  have hM : 0 < M := mul_pos (H.law.factor_positive ..) (H.law.smallness_pos ..)
  refine ⟨b,hb,M/b,div_pos hM hb,fun q hq ℓ hℓ ε he he' U hU hs => ?_⟩
  let a := ε/b
  have ha : 0 < a := div_pos he hb
  have h₀ : |a| ≤ b := by rw [abs_of_pos ha]; exact (div_le_iff₀ hb).mpr (by rwa [← sq])
  have h₁ : size m (a⁻¹ • U) ≤ b := by
    rw [size_scale hU,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    exact hs.trans_eq (div_mul_cancel₀ ε hb.ne').symm
  have hh := output (h (q-p) hq ℓ a hℓ h₀ _ (hU.smul a⁻¹) h₁)
  rw [add_sub_cancel,smul_inv_smul₀ ha.ne',abs_of_pos ha] at hh
  rw [show M/b*ε = a*M by unfold a; ring]
  exact ⟨_,hh⟩

end System
end Vacuum.Cylinder
