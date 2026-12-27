module

public import Vacuum.Repair.Launch

/-!
# Mesh-independent bounds on the discrete spacetime slopes
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {p m : ℕ} {R r M T : ℝ} {U : Field ι} {L : Law ι r}

namespace Law
open Batch
variable (L)

theorem leading_lower (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length < p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) energyScale (L.leading i w) :=
  Controlled.sum Finset.univ (fun j => L.principalGroup i j w) fun j _ =>
    Controlled.sum Finset.univ (fun k => principal (L.A k i j) k j w) fun k _ =>
      (central_control k j w hw).mul_left
        (local_sup hR (L.regularA k i j) [] (by simp;omega))

theorem velocity_lower (hp : 7 ≤ p) (hR : 0 < R) (w : Word) (hw : w.length < p)
    (i : ι) : Controlled (Ω := Batch ι p R r M) energyScale (partJet w (L.action i)) := by
  have hh := (L.comm_action (M := M) hp hR w hw.le i).add (L.leading_lower hp hR w hw i)
  rwa [sub_add_cancel] at hh

theorem velocity_size (hp : 7 ≤ p) (hR : 0 < R) (M : ℝ) :
    ∃ A ≥ (0:ℝ), ∀ q : Batch ι p R r M, size (p-1) (L.rhs R q.τ q.U) ≤ A*size p q.U := by
  have hq : Quadratic (Ω := Batch ι p R r M) energyScale
      (fun q => energy (p-1) (L.rhs R q.τ q.U)) :=
    Quadratic.sum (words (p-1)) (fun w q => ∑ i, square (partJet w (L.action i) q))
      fun w hw => Quadratic.sum Finset.univ (fun i q => square (partJet w (L.action i) q))
        fun i _ => (L.velocity_lower hp hR w (by have := mem_words.mp hw;omega) i).quadratic
  obtain ⟨A,hA,hb⟩ := hq
  refine ⟨Real.sqrt A,Real.sqrt_nonneg _,fun q => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _))
  rw [size_sq,mul_pow,Real.sq_sqrt hA]
  exact (le_abs_self _).trans (hb q)

end Law

namespace Launch

variable (H : Launch L m R T U)

include H

theorem velocities (w : Word) :
    ∃ A ≥ (0:ℝ), ∀ (μ : Mesh) n, μ.time n ≤ T → ∀ i x,
      |jet w (L.rhs R μ.τ (L.path R U μ n) i) x| ≤ A := by
  let p := w.length + 7
  have hp : 7 ≤ p := by unfold p;omega
  obtain ⟨B,hB,hb⟩ := H.higher (p-1)
  obtain ⟨C,hC,hc⟩ := H.higher p
  obtain ⟨A,hA,ha⟩ := L.velocity_size hp H.space (embedding R * B)
  refine ⟨_,mul_nonneg (embedding_nonneg R) (mul_nonneg hA hC),fun μ n hn i x => ?_⟩
  have hs := H.slice hn
  have hv := H.values hn
  let q : Batch ι p R r (embedding R*B) :=
    ⟨L.path R U μ n,μ.τ,μ.pos,μ.small,hs,hv,fun v hv' j y =>
      (hs.sup H.space v (m := p-1) (by omega) j y).trans (mul_le_mul_of_nonneg_left
        (hb μ n hn) (embedding_nonneg R))⟩
  apply ((L.rhs_slice H.space hs hv μ.τ).sup H.space w (m := p-1) (by unfold p;omega) i x).trans
  exact mul_le_mul_of_nonneg_left ((ha q).trans (mul_le_mul_of_nonneg_left
    (hc μ n hn) hA)) (embedding_nonneg R)

theorem jet_update (μ : Mesh) (n : ℕ) (hn : μ.time n ≤ T)
    (i : ι) (w : Word) :
    jet w (L.path R U μ (n+1) i) =
      jet w (L.path R U μ n i) +
        (μ.s*μ.step) • jet w (L.rhs R μ.τ (L.path R U μ n) i) := by
  have hs := H.slice hn
  have hv := L.rhs_slice H.space hs (H.values hn) μ.τ
  change jet w (L.path R U μ n i + (μ.s*μ.step) • L.rhs R μ.τ (L.path R U μ n) i) = _
  rw [jet_add_smooth (hs.smooth i) (((hv.test i).smul _).smooth),
    jet_smul_smooth (hv.smooth i)]

end Launch

end Wave
end Vacuum.Repair
