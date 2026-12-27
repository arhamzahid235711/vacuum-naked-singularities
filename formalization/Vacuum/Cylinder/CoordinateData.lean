module

public import Vacuum.Cylinder.CoordinateSystem

/-!
# Support and top-order size of the auxiliary coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

namespace System
variable {ι : Type} [Fintype ι] {R r ℓ a T : ℝ} {d : Event}

def mark (d : Event) (ℓ a t : ℝ) : Extra → Space → ℝ
  | .inl false => fun _ => ℓ
  | .inl true => fun _ => a
  | .inr none => fun _ => d.1 + ℓ*t
  | .inr (some i) => fun x => d.2 i + ℓ*x i

def label (d : Event) (ℓ a : ℝ) (i : Extra) : Scalar := gate 2 * mark d ℓ a 0 i

def initial (d : Event) (ℓ a : ℝ) (U : Wave.Field ι) : Wave.Field (Bundle ι) :=
  Sum.elim U (label d ℓ a)

theorem mark_smooth (d : Event) (ℓ a t : ℝ) (i : Extra) : ContDiff ℝ ∞ (mark d ℓ a t i) := by
  rcases i with (_|_)|(_|i)
  all_goals try exact contDiff_const
  exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

theorem label_slice (d : Event) (ℓ a : ℝ) : Slice 4 (label d ℓ a) := by
  constructor
  · exact fun i => (gate_smooth _).mul (mark_smooth _ _ _ _ i)
  intro i x hx
  simp [label,gate_outside (s := 2) (x := x) (by norm_num) (by linarith)]

omit [Fintype ι] in
theorem initial_slice {U : Wave.Field ι} (hu : Slice 4 U) :
    Slice 4 (initial d ℓ a U) := by
  have he := label_slice d ℓ a
  constructor
  · rintro (i|i)
    · exact hu.smooth i
    exact he.smooth i
  rintro (i|i)
  · exact hu.outside i
  exact he.outside i

theorem energy_sum {η : Type} [Fintype η] (m : ℕ) (U : Wave.Field ι) (V : Wave.Field η) :
    energy m (Sum.elim U V) = energy m U + energy m V := by
  simp only [energy,wordEnergy,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]

theorem initial_bound (m : ℕ) (U : Wave.Field ι) :
    size m (initial d ℓ a U) ≤ size m U + size m (label d ℓ a) := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _ _) (size_nonneg _ _))
  rw [size_sq,initial,energy_sum,add_sq,size_sq,size_sq]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (size_nonneg _ _)) (size_nonneg _ _))) _

lemma label_coord (d : Event) (ℓ a : ℝ) (i : Index) :
    label d ℓ a (.inr (some i)) =
      d.2 i • gate 2 + ℓ • label (0:Event) 1 0 (.inr (some i)) := by
  ext x
  simp [label,mark]
  ring


theorem label_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ e, 0 ≤ e → ∀ d : Event, ‖d‖ ≤ e →
      ∀ ℓ a : ℝ, |ℓ| ≤ e → |a| ≤ e → size m (label d ℓ a) ≤ C*e := by
  let B := 1 + embedding 4 * (size (m+2) (label 0 1 1) + size (m+2) (label 0 1 0))
  have hb : 0 < B := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (embedding_nonneg _)
    (add_nonneg (size_nonneg _ _) (size_nonneg _ _)))
  obtain ⟨K,hK,hk⟩ := slice_cost Extra m (R := 4) (by norm_num)
  refine ⟨K*(B+B),by positivity,fun e he d hd ℓ a hℓ ha => ?_⟩
  rw [mul_assoc]
  apply hk _ (by positivity)
  refine ⟨label_slice _ _ _,fun i w hw x => ?_⟩
  have h0 := label_slice 0 1 0
  have hg : |jet w (gate 2) x| ≤ B := by
    have h := (label_slice 0 1 1).sup (m := m+2) (by norm_num) w (by omega) (.inl false) x
    rw [show label 0 1 1 (.inl false) = gate 2 by ext; simp [label,mark]] at h
    unfold B
    exact h.trans (le_add_of_nonneg_of_le zero_le_one
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (size_nonneg _ _)) (embedding_nonneg _)))
  have hm {q : ℝ} (hq : |q| ≤ e) :
      |jet w (q • gate 2) x| ≤ B*e := by
    rw [jet_smul_smooth (gate_smooth _) _ _,Pi.smul_apply,smul_eq_mul,abs_mul,mul_comm B]
    exact mul_le_mul hq hg (abs_nonneg _) he
  have hp : B*e ≤ (B+B)*e := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) he
  rcases i with (_|_)|(_|j)
  · rw [show label d ℓ a (.inl false) = ℓ • gate 2 by ext; simp [label,mark,mul_comm]]
    exact (hm hℓ).trans hp
  · rw [show label d ℓ a (.inl true) = a • gate 2 by ext; simp [label,mark,mul_comm]]
    exact (hm ha).trans hp
  · rw [show label d ℓ a (.inr none) = d.1 • gate 2 by ext; simp [label,mark,mul_comm]]
    apply le_trans _ hp
    exact hm (by rw [← Real.norm_eq_abs]; exact (le_max_left _ _).trans hd)
  have hj : |d.2 j| ≤ e := (PiLp.norm_apply_le d.2 j).trans ((le_max_right _ _).trans hd)
  rw [label_coord,jet_add_smooth (f := d.2 j • gate 2) (g := ℓ • label 0 1 0 (.inr (some j)))
    ((gate_smooth 2).const_smul (d.2 j)) ((h0.smooth _).const_smul ℓ),
    jet_smul_smooth (h0.smooth _) _ _,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hm hj) ?_)
  rw [abs_mul,mul_comm B]
  apply mul_le_mul hℓ _ (abs_nonneg _) he
  exact (h0.sup (m := m+2) (by norm_num) w (by omega) _ _).trans
    (le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (size_nonneg _ _)) (embedding_nonneg _)))

end System
end Vacuum.Cylinder
