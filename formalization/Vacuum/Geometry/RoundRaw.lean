module

public import Vacuum.Geometry.RoundFrozen
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
The spin operators on the entire signed coordinate chart, including
exact commutation with temporal conormal derivatives. The rightmost
angular derivative uses just the advertised ordinary order.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Filter
open scoped Topology

def rawA (x : Vec) : ℂ := ↑(factor x)

def rawB (δ : ℝ) (x : Vec) : ℂ := rawA x * δ * I

def rawC (δ m : ℝ) (x : Vec) : ℂ := m * ((δ:ℂ) * x 2 + I * x 3)

def raw (δ m : ℝ) (f : Scalar) (x : Vec) :=
  rawA x * du 2 f x + rawB δ x * du 3 f x + rawC δ m x * f x

variable {J : List Slot} {u v : ℝ} {z : Point} {f : Scalar} {x : Vec}

theorem raw_cut (δ m : ℝ) (h : DifferentiableAt ℝ f (place u v z)) :
    raw δ m f (place u v z) = edth δ m (f ∘ place u v) z := by
  rw [edth,(d_angled h).1,(d_angled h).2,raw,rawB,rawC,rawA,(chart_spin u v z).1]
  simp [du,conormal,place]
  ring

theorem raw_frozen (δ m : ℝ) : Frozen rawA ∧ Frozen (rawB δ) ∧ Frozen (rawC δ m) :=
  ⟨Frozen.factor,(Frozen.factor.mul (Frozen.const _)).mul (Frozen.const _),
    (Frozen.const _).mul (((Frozen.const _).mul (Frozen.coord (j:=2) (.inl rfl))).add
      ((Frozen.const _).mul (Frozen.coord (j:=3) (.inr rfl))))⟩

theorem raw_coeff (δ m : ℝ) (x : Vec) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n rawA x ∧ ContDiffAt ℝ n (rawB δ) x ∧ ContDiffAt ℝ n (rawC δ m) x := by
  have hh : ContDiffAt ℝ n rawA x := ofRealCLM.contDiff.contDiffAt.comp x
    (show ContDiffAt ℝ n factor x by unfold factor; fun_prop)
  refine ⟨hh,(hh.mul contDiffAt_const).mul contDiffAt_const,?_⟩
  have hd (i : Slot) : ContDiffAt ℝ n (fun y => (y i:ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x ((coord i).contDiff.contDiffAt)
  exact contDiffAt_const.mul ((contDiffAt_const.mul (hd 2)).add (contDiffAt_const.mul (hd 3)))

theorem raw_regular (δ m : ℝ) {k : ℕ} (h : ContDiffAt ℝ (↑(k+1:ℕ)) f x) :
    ContDiffAt ℝ k (raw δ m f) x := by
  obtain ⟨ha,hb,hc⟩ := raw_coeff δ m x k
  exact ((ha.mul (du_reg h 2)).add (hb.mul (du_reg h 3))).add
    (hc.mul (h.of_le (Nat.cast_le.mpr (Nat.le_succ _))))

theorem raw_commutes (δ m : ℝ) (ht : temporal J)
    (h : ContDiffAt ℝ (↑(J.length+1:ℕ)) f x) :
    iter J (raw δ m f) x = raw δ m (iter J f) x := by
  obtain ⟨ha,hb,hc⟩ := raw_coeff δ m x J.length
  obtain ⟨hu,hv,hw⟩ := raw_frozen δ m
  have hf := h.of_le (Nat.cast_le.mpr (Nat.le_succ J.length))
  have h₂ := du_reg h 2
  have h₃ := du_reg h 3
  unfold raw
  rw [iter_add ((ha.mul h₂).add (hb.mul h₃)) (hc.mul hf) le_rfl,
    iter_add (ha.mul h₂) (hb.mul h₃) le_rfl,hu.iter ht h₂,hv.iter ht h₃,hw.iter ht hf,
    iter_du _ _ h,iter_du _ _ h]

end Vacuum.Geometry.Spin.Spherical.Round
