module

public import Vacuum.Geometry.RoundDriftSplit
public import Vacuum.Geometry.AngularProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The principal angular error costs one angular derivative of the
shape in volume only. Its low factor has precisely the original
order floor((n+1)/2), even in the differentiated term. The
unweighted v derivative of the shape does not occur.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex

variable {n k : ℕ} {f g : Signal n} {i : Slot}

theorem velocity_control (n : ℕ) (hk : k ≤ n) (i j : Slot) :
    Control k (fun s : Site n => fun x => (velocity s.E i j x : ℂ)) (fun s => s.geom k) := by
  refine ⟨fun s => ofRealCLM.contDiff.contDiffAt.comp _
    ((s.fields.velocity_reg i j).of_le (Nat.cast_le.mpr hk)),fun s => s.geom_nonneg _,?_⟩
  intro K hc hp
  refine ⟨1,zero_le_one,fun s _ => ?_⟩
  rw [one_mul]
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg (fun _ _ => sumSq_nonneg ..))
  exact Finset.single_le_sum (f:=fun t => sumSq k (Defect.velocities.field t (velocity s.E)) s.x)
    (fun _ _ => sumSq_nonneg ..) (Finset.mem_univ (i,j))

theorem velocity_levels (n : ℕ) (i j : Slot) :
    TwoLevels (fun s : Site n => fun x => (velocity s.E i j x : ℂ))
      (fun s => s.geom n) (fun s => s.geom (low n)) :=
  ⟨velocity_control _ le_rfl _ _,velocity_control _ (low_le n) _ _⟩

namespace Site

variable (s : Site n)

def anglesOf (f : Signal n) := angularSum n (f s) s.x

def driftCost (f g : Signal n) :=
  s.curv n + 2*s.quadraticCost + (s.anglesOf f + s.anglesOf g) * s.geom (low n)

theorem angles_nonneg (f : Signal n) : 0 ≤ s.anglesOf f := angularSum_nonneg ..

theorem drift_low :
    mag (-(1/3)) s.x * s.geom (low n) * s.geom n ≤ s.quadraticCost := by
  rw [mul_assoc,mul_comm (s.geom (low n))]
  exact mul_le_mul_of_nonneg_right (mag_anti s.annular (by norm_num))
    (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))

theorem drift_geometric : s.geom n * s.geom (low n) ≤ s.quadraticCost := by
  have ht := mag_anti s.annular (by norm_num : -(5/6:ℝ) ≤ 0)
  rw [mag_zero] at ht
  exact le_mul_of_one_le_left (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _)) ht

theorem drift_total (f g : Signal n) :
    s.curv n + 2*s.quadraticCost ≤ s.driftCost f g :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg (s.angles_nonneg _) (s.angles_nonneg _))
    (s.geom_nonneg _))

theorem drift_curv (f g : Signal n) : s.curv n ≤ s.driftCost f g :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) s.quadraticCost_nonneg)).trans
    (s.drift_total _ _)

theorem drift_quadratic (f g : Signal n) : s.quadraticCost ≤ s.driftCost f g := by
  apply le_trans _ (s.drift_total _ _)
  linarith only [s.curv_nonneg n,s.quadraticCost_nonneg]

end Site

structure Advected (f : Signal n) : Prop where
  regular : ∀ s, ContDiffAt ℝ (↑(n+1:ℕ)) (f s) s.x
  low_bound : Control (low n) f (fun s => mag (-(1/3)) s.x * s.geom (low n))
  vertical : Control n (fun s => du 0 (f s)) (fun s => s.curv n + s.geom n)

namespace Advected

theorem push (h : Advected f) (g : Signal n) (i : Slot) :
    Control n (fun s : Site n => pushed s.E i (f s)) (fun s => s.driftCost f g) := by
  have hv : Control n (fun s x => du 0 (f s) x * (velocity s.E i 0 x:ℂ))
      (fun s => s.driftCost f g) := by
    apply (h.low_bound.inner h.vertical (velocity_levels n i 0) h.regular).mono
    intro s
    apply le_trans _ (s.drift_total _ _)
    rw [add_mul]
    linarith only [s.drift_low,s.drift_geometric,
      mul_le_of_le_one_right (s.curv_nonneg n) s.geom_small]
  have ha (j : Slot) (hj : Horizontal j) :
      Control n (fun s x => du j (f s) x * (velocity s.E i j x:ℂ))
        (fun s => s.driftCost f g) := by
    have hr := Control.self n (fun s => du j (f s)) (fun s => du_reg (h.regular s) j)
    apply (h.low_bound.inner hr (velocity_levels n i j) h.regular).mono
    intro s
    apply add_le_add _ (mul_le_mul_of_nonneg_right
      ((angularSum_ge hj ..).trans (le_add_of_nonneg_right (s.angles_nonneg g)))
        (s.geom_nonneg _))
    linarith only [s.drift_low,s.curv_nonneg n,s.quadraticCost_nonneg]
  exact ((hv.add (ha 2 (.inl rfl))).add (ha 3 (.inr rfl))).eq fun s x => by
    unfold pushed
    ring

end Advected
end Vacuum.Geometry.Spin.Spherical.Calc
