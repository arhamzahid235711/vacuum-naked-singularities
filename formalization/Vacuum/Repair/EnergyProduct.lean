module

public import Vacuum.Repair.LiftWave

/-!
# Homogeneous top-order Sobolev cost for multiplication by smooth bounded jet-dependent coefficients
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι θ κ : Type} [Fintype ι] [Fintype θ] [Fintype κ] {m : ℕ} {r : ℝ}

def multiply (A : κ → ι → State θ → ℝ) (V : Wave.Field θ) (U : Wave.Field ι) :
    Wave.Field κ :=
  fun j x => ∑ i, A j i (atPoint V x) * U i x

structure Environment (ι θ : Type) [Fintype θ] (m : ℕ) (r : ℝ) where
  U : Wave.Field ι
  compact : Slice 4 U
  bg : Batch θ m 4 r (embedding 4)
  bound : bg.energyScale ≤ 1

namespace Environment

def energyOf (q : Environment ι θ m r) := size m q.U
def active (i : ι) : Fields (Environment ι θ m r) := fun q => q.U i
def fixed (f : State θ → ℝ) : Fields (Environment ι θ m r) := fun q => Batch.eval f q.bg

variable {f : State θ → ℝ}

theorem product (hm : 7 ≤ m) (hf : Coeff r f) (i : ι) (w : Word) (hw : w.length ≤ m) :
    Controlled (Ω:=Environment ι θ m r) energyOf (partJet w (fixed f * active i)) := by
  have h₁ : Nice (Ω:=Environment ι θ m r) (fixed f) := fun q => Batch.eval_nice hf q.bg
  have h₂ : Nice (Ω:=Environment ι θ m r) (active i) := fun q => q.compact.smooth i
  apply Controlled.jet_product h₁ h₂
  intro u v huv
  by_cases hu : u.length+3 ≤ m
  · obtain ⟨A,hA,ha⟩ := (Batch.eval_sup (R:=4) (M:=embedding 4) hf u hu).estimate
    refine ⟨A,hA,fun q => ?_⟩
    exact (q.compact.l2 (m:=m) v (by omega) i).mul_left
      ((Batch.eval_nice hf).jet u q.bg) (ha q.bg)
  obtain ⟨A,hA,ha⟩ := Batch.eval_high (R:=4) (M:=embedding 4) hm hf u (by omega) (by omega)
  refine ⟨A * embedding 4,mul_nonneg hA (embedding_nonneg _),fun q => ?_⟩
  have hp := (ha q.bg).mono (mul_le_of_le_one_right hA q.bound)
  rw [mul_assoc,mul_comm A]
  exact hp.mul (jet_smooth (q.compact.smooth i) v)
    (q.compact.sup (m:=m) (by norm_num) v (by omega) i)

omit [Fintype κ] in
theorem row (hm : 7 ≤ m) {A : κ → ι → State θ → ℝ} (h : ∀ j i, Coeff r (A j i))
    (j : κ) (w : Word) (hw : w.length ≤ m) :
    Controlled (Ω:=Environment ι θ m r) energyOf
      (partJet w (fun q => multiply A q.bg.U q.U j)) :=
  Controlled.jet_sum Finset.univ (fun i => fixed (A j i) * active i)
    (fun i _ => Nice.mul (fun q => Batch.eval_nice (h j i) q.bg)
      (fun q => q.compact.smooth i)) w (fun i _ => product hm (h j i) i w hw)

theorem cost (hm : 7 ≤ m) {A : κ → ι → State θ → ℝ} (h : ∀ j i, Coeff r (A j i)) :
    ∃ C ≥ (0:ℝ), ∀ q : Environment ι θ m r,
      size m (multiply A q.bg.U q.U) ≤ C * size m q.U := by
  have hs : Quadratic (Ω:=Environment ι θ m r) energyOf
      (fun q => energy m (multiply A q.bg.U q.U)) :=
    Quadratic.sum (Ω:=Environment ι θ m r) (e:=energyOf) (words m) (fun w q => wordEnergy (multiply A q.bg.U q.U) w)
      fun w hw => Quadratic.sum (Ω:=Environment ι θ m r) (e:=energyOf) Finset.univ
        (fun j q => square (jet w (multiply A q.bg.U q.U j)))
        fun j _ => (row hm h j w (mem_words.mp hw)).quadratic
  obtain ⟨A,hA,ha⟩ := hs
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,fun q => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _))
  rw [size_sq,mul_pow,Real.sq_sqrt hA]
  exact (le_abs_self _).trans (ha q)

end Environment

theorem multiply_cost (hm : 7 ≤ m) {A : κ → ι → State θ → ℝ} (h : ∀ j i, Coeff r (A j i)) :
    ∃ C > (0:ℝ), ∀ V, Slice 4 V → size m V ≤ 1 → (∀ x, ‖atPoint V x‖ ≤ r) →
      ∀ U, Slice 4 U → Slice 4 (multiply A V U) ∧ size m (multiply A V U) ≤ C * size m U := by
  obtain ⟨C,hC,hc⟩ := Environment.cost hm h
  refine ⟨C+1,by positivity,fun V hv he hr U hu => ⟨⟨fun j => ?_,fun j x hx => ?_⟩,?_⟩⟩
  · exact ContDiff.sum (s:=Finset.univ) (fun i _ => ((h j i).comp hv hr).mul (hu.smooth i))
  · simp [multiply,hu.outside _ x hx]
  let q : Environment ι θ m r := ⟨U,hu,⟨V,1,one_pos,le_rfl,hv,hr,fun w hw i x =>
    (hv.sup (m:=m) (by norm_num) w (by omega) i x).trans
      (mul_le_of_le_one_right (embedding_nonneg _) he)⟩,he⟩
  exact (hc q).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (size_nonneg _ _))

end LocalWave
end Vacuum.Repair
