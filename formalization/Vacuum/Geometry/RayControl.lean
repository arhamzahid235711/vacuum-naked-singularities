module

public import Vacuum.Geometry.RaySource
import Mathlib.Tactic.NormNum

/-!
Tame estimates adapted to the singular transport equations. The
linear connection term is kept separate at its own size. Charging
it to the entire geometric bootstrap would not improve that estimate.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter Complex
open scoped Topology ComplexConjugate

variable {n : ℕ} {p q a : ℝ} {f g : Signal n} {K : Set Vec}

def Site.rayCost (s : Site n) (q : ℝ) (g : Signal n) :=
  s.curv n + weightedSum n q (g s) s.x + s.quadraticCost

def RayBound (p q : ℝ) (f g : Signal n) :=
  Control n f (fun s => mag (-p) s.x * s.rayCost q g)

namespace RayBound

theorem curvature (q : ℝ) (g : Signal n) (i : Fin 5) (h : -p ≤ curvatureExponent i) :
    RayBound p q (fun s => s.curvature i) g := by
  apply (slot_control n le_rfl i).mono
  intro s
  exact mul_le_mul (mag_anti s.annular h)
    ((le_add_of_nonneg_right (weightedSum_nonneg ..)).trans
     (le_add_of_nonneg_right s.quadraticCost_nonneg)) (s.curv_nonneg n) (mag_nonneg ..)

theorem linear (h : q ≤ p) (hr : ∀ s, ContDiffAt ℝ n (g s) s.x) :
    RayBound p q g g := by
  have h0 : Control n g (fun s => sumSq n (g s) s.x) :=
    ⟨hr,fun _ => sumSq_nonneg ..,fun _ _ => ⟨1,zero_le_one,fun _ _ => (one_mul _).symm.le⟩⟩
  apply h0.mono
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (s.curv_nonneg n)).trans
      (le_add_of_nonneg_right s.quadraticCost_nonneg)) (mag_nonneg (-p) s.x))
  unfold weightedSum
  rw [← mul_assoc,← mag_add s.annular]
  have hm := mag_anti s.annular (show -p + q ≤ 0 by linarith)
  rw [mag_zero] at hm
  exact le_mul_of_one_le_left (sumSq_nonneg ..) hm

theorem quadratic (q : ℝ) (g : Signal n) (h : -p + -(5/6) ≤ a) (hf : Quadratic f a) :
    RayBound p q f g := by
  apply (show TwoLevels f _ _ from hf).high.mono
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (s.curv_nonneg n)
      (weightedSum_nonneg n q (g s) s.x))) (mag_nonneg (-p) s.x))
  unfold Site.quadraticCost
  rw [← mul_assoc (mag (-p) s.x),← mag_add s.annular]
  exact mul_le_mul_of_nonneg_right (mag_anti s.annular h)
    (mul_nonneg (s.geom_nonneg n) (s.geom_nonneg (low n)))

theorem estimate (hf : RayBound p q f g) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s, s.x ∈ K →
      weightedSum n p (f s) s.x ≤ A * s.rayCost q g := by
  obtain ⟨A,ha,he⟩ := Control.estimate hf hc hk
  refine ⟨A,ha,fun s hs => ?_⟩
  apply (mul_le_mul_of_nonneg_left (he s hs) (mag_nonneg p s.x)).trans
  rw [mul_left_comm,← mul_assoc (mag p s.x),← mag_add s.annular,add_neg_cancel,mag_zero,one_mul]

end RayBound

theorem incoming_bound (n : ℕ) :
    RayBound (4/3) 0 (fun s : Site n => normal (Bm s.M s.E))
      (fun s => Bm s.M s.E) := by
  let g : Signal n := fun s => Bm s.M s.E
  have hw := RayBound.curvature (p:=4/3) 0 g 0 (by norm_num [curvatureExponent])
  have hl := RayBound.linear (p:=4/3) (q:=0) (g:=g) (by norm_num)
    (fun s => s.fields.entry_reg .Bm)
  have hq := RayBound.quadratic (p:=4/3) 0 g (by norm_num : -(4/3:ℝ) + -(5/6) ≤ -(1/3) + -(1/3))
    ((entry_geometry n .Bbar (by norm_num [Entry.exponent])).quadratic
      (entry_geometry n .Bm (by norm_num [Entry.exponent])))
  unfold RayBound at hw hl hq ⊢
  exact ((hw.neg.add ((hl.smooth rho_coeff).factor 2)).sub (hq.factor 2)).congr
    fun s => s.fields.incoming_source.symm

theorem transverse_bound (n : ℕ) :
    RayBound (-(1/2)) (-(1/2)) (fun s : Site n => normal (s.connection .CL))
      (fun s => s.connection .BL) := by
  let g : Signal n := fun s => s.connection .BL
  have hw := RayBound.curvature (p:=-(1/2)) (-(1/2)) g 3 (by norm_num [curvatureExponent])
  have hl := RayBound.linear (p:=-(1/2)) (q:=-(1/2)) (g:=g) le_rfl
    (fun s => s.fields.entry_reg .BL)
  have hb := entry_geometry n .BL (a:=0) (by norm_num [Entry.exponent])
  have h₁ := RayBound.quadratic (p:=-(1/2)) (-(1/2)) g
    (by norm_num : -(-(1/2:ℝ)) + -(5/6) ≤ 0 + 0)
    ((entry_geometry n .Cm (by norm_num [Entry.exponent])).quadratic hb.cnj)
  have h₂ := RayBound.quadratic (p:=-(1/2)) (-(1/2)) g
    (by norm_num : -(-(1/2:ℝ)) + -(5/6) ≤ 0 + 0)
    ((entry_geometry n .Cbar (by norm_num [Entry.exponent])).quadratic hb)
  unfold RayBound at hw hl h₁ h₂ ⊢
  exact (hw.sub (((hl.cnj.smooth rho_coeff).add h₁).add h₂)).congr
    fun s => s.fields.transverse_source.symm

end Vacuum.Geometry.Spin.Spherical.Calc
