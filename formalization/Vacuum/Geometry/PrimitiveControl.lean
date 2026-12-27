module

public import Vacuum.Geometry.ProductControl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Control of the primitive geometric and curvature fields directly from
the displayed norms. Bₘ, B_{m̄} have squared exponent −1/3 and C_L
has squared exponent 3/2. The zeroth curvature slot has −4/3.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Shell Complex

variable {n k : ℕ} {a b : ℝ} {f : Signal n}

def CoeffBound (f : Signal n) (a : ℝ) : Prop :=
  TwoLevels f (fun s => mag a s.x * s.geom n) (fun s => mag a s.x * s.geom (low n))

def SlotBound (f : Signal n) (a : ℝ) : Prop :=
  TwoLevels f (fun s => mag a s.x * s.curv n) (fun s => mag a s.x * s.curv (low n))

def Quadratic (f : Signal n) (a : ℝ) : Prop :=
  TwoLevels f (fun s => mag a s.x * (s.geom n * s.geom (low n)))
    (fun s => mag a s.x * (s.geom (low n) * s.geom (low n)))

def Demand (f : Signal n) (a : ℝ) : Prop :=
  Control n f (fun s => mag a s.x * s.products)

def curvatureExponent (i : Fin 5) : ℝ :=
  if i=0 then -(4/3) else if i=1 then 0 else 1/2

theorem curvature_cancel {x : Vec} (h : Annular x) (i : Fin 5) :
    mag (curvatureExponent i) x * curvatureWeight (x 0/x 1) i.val = 1 := by
  have hs (a : ℝ) : mag (-a) x * mag a x = 1 := by rw [← mag_add h,neg_add_cancel,mag_zero]
  fin_cases i <;> simp [curvatureExponent,curvatureWeight]
  · exact hs (4/3)
  all_goals rw [mul_comm,← one_div]; exact hs (1/2)

theorem entry_control (n : ℕ) (hk : k ≤ n) (i : Entry) :
    Control k (fun s : Site n => s.connection i)
      (fun s => mag (-(i.exponent+i.exponent)) s.x * s.geom k) := by
  have hr (s : Site n) : ContDiffAt ℝ k (s.connection i) s.x :=
    (s.fields.entry_reg i).of_le (Nat.cast_le.mpr hk)
  refine ⟨hr,fun s => mul_nonneg (mag_nonneg ..) (s.geom_nonneg _),?_⟩
  intro K hc hp
  obtain ⟨C,hC,he⟩ := unweight k i.exponent hc hp
  refine ⟨C,hC,fun s hs => ?_⟩
  exact (he _ _ hs s.annular (hr s)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (geometrySum_ge _ _ _ _ _) (mag_nonneg ..)) hC)

theorem entry_geometry (n : ℕ) (i : Entry) (ha : -(i.exponent+i.exponent)=a) :
    CoeffBound (fun s : Site n => s.connection i) a := by
  subst a
  exact ⟨entry_control n le_rfl i,entry_control n (low_le n) i⟩

theorem slot_control (n : ℕ) (hk : k ≤ n) (i : Fin 5) :
    Control k (fun s : Site n => s.curvature i)
      (fun s => mag (curvatureExponent i) s.x * s.curv k) := by
  refine ⟨fun s => (contDiffAt_pi.mp s.fields.W_reg i).of_le (Nat.cast_le.mpr (by omega)),
    fun s => mul_nonneg (mag_nonneg ..) (s.curv_nonneg _),?_⟩
  intro K hc hp
  refine ⟨1,zero_le_one,fun s _ => ?_⟩
  have he := mul_le_mul_of_nonneg_left
    (curvatureSum_ge k (W s.M s.E) s.annular i) (mag_nonneg (curvatureExponent i) s.x)
  rw [← mul_assoc,curvature_cancel s.annular,one_mul] at he
  rw [one_mul]
  exact he

theorem slot_curvature (n : ℕ) (i : Fin 5) (ha : curvatureExponent i=a) :
    SlotBound (fun s : Site n => s.curvature i) a := by
  subst a
  exact ⟨slot_control n le_rfl i,slot_control n (low_le n) i⟩

theorem Control.le_factor {u v : Amount n} (h : Control k f u) {D : ℝ} (hD : 0 ≤ D)
    (hn : ∀ s, 0 ≤ v s) (he : ∀ s, u s ≤ D * v s) : Control k f v := by
  refine ⟨h.regular,hn,?_⟩
  intro K hc hk
  obtain ⟨C,hC,hh⟩ := h.estimate hc hk
  refine ⟨C*D,mul_nonneg hC hD,fun s hs => ?_⟩
  rw [mul_assoc]
  exact (hh s hs).trans (mul_le_mul_of_nonneg_left (he s) hC)

end Vacuum.Geometry.Spin.Spherical.Calc
