module

public import Vacuum.Global.GapSize

/-!
# Pointwise gaps on arbitrary continuous slots

The transport gaps are measured in coordinate components and the
curvature gap in the adapted moving frame. These estimates reconstruct
their values on all continuous vector fields.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart.Comparison
open Geometry

variable (C : Comparison) {p : Vec} {v a b c d : Vec → Vec}

def K₁ (x z : Vec) : Matrix4 :=
  asMap (fun w => C.K w z x) (by
    intro u w
    simp only [K,secondGap,D,map_add,add_apply]
    abel) (by
    intro r u
    simp only [K,secondGap,D,map_smul,smul_apply,smul_add,smul_sub])

def K₂ (x w : Vec) : Matrix4 :=
  D w C.J x + ((C.N.Γ (C.Φ x) (D w C.Φ x)).comp (C.J x)) -
    ((C.J x).comp (C.M.Γ x w))

theorem AO (hv : ContinuousAt v p) : (fun x => C.A (v x) x) =O[𝓝 p] C.R :=
  axisO (T := fun x => fderiv ℝ C.Φ x - C.J x) (C.firstO p) hv

theorem KO (hv : ContinuousAt v p) (ha : ContinuousAt a p) :
    (fun x => C.K (v x) (a x) x) =O[𝓝 p] C.R :=
  axisO (T := fun x => C.K₁ x (a x)) (fun i =>
    axisO (T := fun x => C.K₂ x (axis i)) (C.secondO p i) ha) hv

def Q₁ (x b c d : Vec) : Covec :=
  (rm₁ C.N (C.Φ x) (C.J x b) (C.J x c) (C.J x d)).comp (C.J x) - rm₁ C.M x b c d

def Q₂ (x a c d : Vec) : Covec :=
  (rm₂ C.N (C.Φ x) (C.J x a) (C.J x c) (C.J x d)).comp (C.J x) - rm₂ C.M x a c d

def Q₃ (x a b d : Vec) : Covec :=
  (rm₃ C.N (C.Φ x) (C.J x a) (C.J x b) (C.J x d)).comp (C.J x) - rm₃ C.M x a b d

def Q₄ (x a b c : Vec) : Covec :=
  (rm₄ C.N (C.Φ x) (C.J x a) (C.J x b) (C.J x c)).comp (C.J x) - rm₄ C.M x a b c

namespace Local
variable {C} (h : C.Local p)
include h

theorem here : Gauge C.M C.N C.Φ C.J C.U p := h.gauge.self_of_nhds

theorem nearby : ∀ᶠ y in 𝓝 p, C.Local y := by
  filter_upwards [h.gauge.eventually_nhds,h.frame.eventually_nhds,
    h.regular.eventually (by norm_num)] with x hx he hr
  exact ⟨hx,hr,he⟩

theorem reg (i : Fin 4) : ContDiffAt ℝ 1 (C.e i) p := column_c1 h.regular i

theorem cont (i : Fin 4) : ContinuousAt (C.e i) p := (h.reg i).continuousAt

theorem lift {T : Vec → Covec} {a : Vec → Vec} (ha : ContinuousAt a p)
    (he : ∀ i, (fun x => T x (C.e i x)) =O[𝓝 p] C.R) :
    (fun x => T x (a x)) =O[𝓝 p] C.R :=
  frameO h.here.srcReg.continuousAt h.regular.continuousAt h.frame he ha

theorem QO (ha : ContinuousAt a p) (hb : ContinuousAt b p)
    (hc : ContinuousAt c p) (hd : ContinuousAt d p) :
    (fun x => C.Q x (a x) (b x) (c x) (d x)) =O[𝓝 p] C.R := by
  apply h.lift (T := fun x => C.Q₁ x (b x) (c x) (d x)) ha
  intro i
  apply h.lift (T := fun x => C.Q₂ x (C.e i x) (c x) (d x)) hb
  intro j
  apply h.lift (T := fun x => C.Q₃ x (C.e i x) (C.e j x) (d x)) hc
  intro k
  exact h.lift (T := fun x => C.Q₄ x (C.e i x) (C.e j x) (C.e k x)) hd (C.qO p i j k)

end Local
end Vacuum.Global.Restart.Comparison
