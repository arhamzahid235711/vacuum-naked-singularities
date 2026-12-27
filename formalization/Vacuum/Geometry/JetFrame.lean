module

public import Vacuum.Geometry.JetReal
import Mathlib.Tactic.Linarith

/-! The metric and frame of a smooth scaled launch are compared to the
Minkowski spherical model, first on the entire closed collar and then
on the first strip. The comparison includes the signed front. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex
open scoped Topology ContDiff

def broad := RatioBand.strip (-(5/4)) (1/3)

theorem broad_compact : IsCompact broad := RatioBand.compact _ _

theorem strip_broad {a b : ℝ} (ha : -(5/4) ≤ a) (hb : b ≤ 1/3) :
    RatioBand.strip a b ⊆ broad := by
  intro x hx
  obtain ⟨hv,hu,hz⟩ := RatioBand.strip_iff.mp hx
  exact RatioBand.strip_iff.mpr ⟨hv,⟨ha.trans hu.1,hu.2.trans hb⟩,hz⟩

theorem broad_patch : broad ⊆ patch := by
  intro x hx
  obtain ⟨hv,hu,_⟩ := RatioBand.strip_iff.mp hx
  have hp := zero_lt_one.trans_le hv.1
  have ht := (div_le_iff₀ hp).mp hu.2
  exact ⟨show 0 < x 1 - x 0 from by linarith,hp⟩

theorem collar_broad {δ : ℝ} (h : δ ≤ 1/4) : collar δ ⊆ broad :=
  strip_broad (by linarith) (by linarith)

theorem first_broad {c : ℝ} (h : c < 1) : first c ⊆ broad :=
  strip_broad (by linarith) (by norm_num)

structure Trial (n : ℕ) where
  M : Lorentz
  E : Tetrad
  x : Vec
  S : Set Vec
  e : ℝ
  small : e ≤ 1
  here : x ∈ S
  compact_mem : x ∈ broad
  near : Near n M E S e

namespace Trial

def base (n : ℕ) : Table (Trial n) :=
  ⟨Trial.x,Trial.e,fun p => p.near.nonneg,Trial.small⟩

variable {n m : ℕ}

theorem inside (p : Trial n) : p.x ∈ region := (broad_patch p.compact_mem).1

theorem optical (p : Trial n) : OpticalAt p.M p.E p.x := p.near.regular _ p.here

theorem metric (n : ℕ) (i j : Slot) :
    RClose (base n) n (fun p x => p.M.g x (axis i) (axis j))
      (fun _ x => form x (axis i) (axis j)) := by
  apply compare broad_compact compact_mem
  · intro p
    exact (((p.near.metric _ p.here).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  · intro x _
    exact ((form_regular x _).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact fun p => p.near.metric_size i j _ p.here

theorem frame (n : ℕ) (i j : Slot) :
    RClose (base n) n (fun p x => p.E i x j) (fun _ x => field i x j) := by
  apply compare broad_compact compact_mem
  · intro p
    exact (coord j).contDiff.contDiffAt.comp _ ((p.near.frame _ p.here i).of_le (by simp))
  · intro x hx
    exact (coord j).contDiff.contDiffAt.comp _ (field_regular (broad_patch hx).1 n i)
  exact fun p => p.near.frame_size i j _ p.here

theorem field_dim (i : Slot) (x : Vec) : field i x 0 = if i=0 then 1 else 0 := by
  fin_cases i <;> simp [field]

theorem model (n : ℕ) (f : Scalar) (hf : Calc.coeff f) :
    Close (base n) m (fun _ => f) (fun _ => f) :=
  fixed broad_compact compact_mem (fun _ hx => (hf _ (broad_patch hx)).of_le (by simp))

theorem constant (n k : ℕ) (i : Slot) :
    RClose (base n) k (fun _ x => x i) (fun _ x => x i) :=
  fixed broad_compact compact_mem (fun x _ =>
    ofRealCLM.contDiff.contDiffAt.comp x (coord i).contDiff.contDiffAt)

end Trial
end Vacuum.Geometry.Spin.Spherical.Launch
