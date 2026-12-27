module

public import Vacuum.Geometry.RoundPhysical
import Mathlib.Tactic.FunProp

/-!
Subtraction of the tilted incoming trace in (G8). No eikonal
equation is imposed on f. A smooth approximant is allowed its own
finite regularity reserve, with no quantitative bound in that
reserve. Only order n+1 of f occurs in the displayed norm.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Calc Complex Set Filter
open scoped Topology

def isotropic (τ : Scalar) : System := ⟨0,τ,-raw 1 0 τ⟩

def shifted (f : Vec → ℝ) (x : Vec) := radius x - f x

def tiltTrace (f : Vec → ℝ) (x : Vec) : ℂ := ↑(-1 / shifted f x)

structure Offsets (f g : Vec → ℝ) (n : ℕ) (u v : ℝ) : Prop where
  regular₁ : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) f (place u v z)
  regular₂ : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) g (place u v z)
  positive₁ : ∀ z, 0 < shifted f (place u v z)
  positive₂ : ∀ z, 0 < shifted g (place u v z)
  same : ∀ z ∈ punctured, ∀ᶠ x in 𝓝 (place u v z), g (changeChart x) = f x

variable {M N : Lorentz} {E F : Tetrad} {f g : Vec → ℝ} {τ : Scalar} {n : ℕ}
    {u v : ℝ} {K : Set Vec}

theorem isotropic_valid (h : sliceReg (n+2) τ u v) : (isotropic τ).Valid n u v := by
  refine ⟨fun _ => contDiffAt_const,h,fun _ => Eventually.of_forall fun x => ?_⟩
  change -raw 1 0 τ x = raw (-1) 2 (fun _ => 0) x - raw 1 0 τ x
  simp [raw,du]

theorem tiltTrace_regular (h : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) f (place u v z))
    (hp : ∀ z, 0 < shifted f (place u v z)) :
    sliceReg (n+2) (tiltTrace f) u v := by
  intro z
  have hr : ContDiffAt ℝ (↑(n+2:ℕ)) radius (place u v z) := by unfold radius; fun_prop
  exact ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.div
    (hr.sub (h z)) (hp z).ne')

theorem Offsets.pair (h : Offsets f g n u v) :
    Pair (isotropic (tiltTrace f)) (isotropic (tiltTrace g)) n u v := by
  refine ⟨isotropic_valid (tiltTrace_regular h.regular₁ h.positive₁),
    isotropic_valid (tiltTrace_regular h.regular₂ h.positive₂),
    fun _ _ => Eventually.of_forall fun _ => by simp [isotropic],?_⟩
  intro z hz
  filter_upwards [h.same z hz] with x hx
  have he : radius (changeChart x) = radius x := by
    change (x 1 + 0) - (x 0 + 0) = x 1 - x 0
    simp
  simp only [isotropic,tiltTrace,shifted,hx,he]

def deltaTrace (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) := incomingTrace M E - tiltTrace f

def deltaSource (M : Lorentz) (E : Tetrad) (f : Vec → ℝ) :=
  rawSource M E 0 + raw 1 0 (tiltTrace f)

theorem delta_slice (h : ∀ z, OpticalAt M E (place u v z)) (n : ℕ) (f : Vec → ℝ) :
    slice u v (highSum 0 n (shapeScalar M E 0 - tiltTrace f)) =
    slice u v (angularSum n (deltaTrace M E f)) := by
  refine MeasureTheory.setIntegral_congr_fun disk_measurable fun z _ => ?_
  have he : shapeScalar M E 0 - tiltTrace f =ᶠ[𝓝 (place u v z)] deltaTrace M E f :=
    (h z).optical_near.mono fun _ hy => congrArg (· - _) hy.scalarN_eq
  simp only [highSum,ite_true,add_zero,angularSum_congr he]

theorem tilted_gain (n : ℕ) (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N E F f g u v, onTile K u v →
      Atlas M N E F n u v → Offsets f g n u v →
      slice u v (angularSum n (Bm M E)) ≤ C *
        (slice u v (angularSum n (deltaTrace M E f)) +
          slice u v (angularSum n (deltaTrace N F g)) +
          slice u v (sumSq n (deltaSource M E f)) +
          slice u v (sumSq n (deltaSource N F g))) := by
  obtain ⟨C,hC,hb⟩ := conormal_comparison true n hc hk
  refine ⟨C,hC,fun _ _ _ _ f g u v ht h hl => ?_⟩
  simpa only [target,bill,spin,physical,System.difference,isotropic,
    Bool.not_true,ite_true,Bool.false_eq_true,ite_false,sub_zero,sub_neg_eq_add,
    delta_slice h.optical₁,delta_slice h.optical₂,shearN_eq,deltaSource] using
    hb _ _ u v ht ((h.pair (a:=0) (.inl rfl)).difference hl.pair)

end Vacuum.Geometry.Spin.Spherical.Round
