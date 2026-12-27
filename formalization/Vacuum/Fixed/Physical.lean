module

public import Vacuum.Fixed.AxialData
public import Vacuum.Fixed.Geometric
import Mathlib.Tactic.Ring

/-!
# The two angular prescriptions after cut detection

The cap hypotheses at the radii of the two trial balls are those
of Geometric plus the recording of the physical angular fields.
The output includes pointwise equality of the cuts in both cases.
Only on this cut is the angular change of labels applied.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
namespace Zonal

def Twist.scale (ε : ℝ) (z : Twist) : Twist where
  b t := ε * z.b t
  b₁ t := ε * z.b₁ t
  b₂ t := ε * z.b₂ t
  b₃ t := ε * z.b₃ t

theorem Target.scale {k : ℕ} {z : Coeff} {u : Twist} (h : Target k z u) (ε : ℝ) :
    Target k (ε • z) (u.scale ε) := by
  have a := h.regular
  refine ⟨⟨a.val.const_mul _,a.one.const_mul _,a.two.const_mul _,a.three.const_mul _,
    fun _ ht => (a.d₀ _ ht).const_mul _,fun _ ht => (a.d₁ _ ht).const_mul _,
    fun _ ht => (a.d₂ _ ht).const_mul _⟩,?_,?_⟩
  · intro t ht
    simp only [Twist.scale,h.odd t ht]
    ring
  have he : (u.scale ε).A = fun t => ε*u.A t := by
    funext t; dsimp [Twist.scale,Twist.A]; ring
  intro i
  rw [he,moment_scale,← h.curl i,unweight_apply,unweight_apply]
  cases i with
  | zero => simp
  | succ i =>
    rw [addMeanZero_succ,addMeanZero_succ]
    exact mul_left_comm _ _ _

theorem Relabel.Regular.bijective {r : Relabel} (h : r.Regular)
    (hl : r.F (-1) = -1) (hr : r.F 1 = 1) : BijOn r.F heights heights := by
  have hm : StrictMonoOn r.F heights := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := r.j) (convex_Icc _ _) h.cont
    · rw [interior_Icc]
      exact fun t ht => (h.derivative t ht).hasDerivWithinAt
    · rw [interior_Icc]
      exact h.orient
  have hy := intermediate_value_Icc ordered h.cont
  rw [hl,hr] at hy
  exact ⟨h.maps,hm.injOn,hy⟩

/-- The same metric and meridional drift enter the cut calculation
and the angular fields. The height map covers the whole sphere. -/
structure Angles.OnCut (y : Angles) (u : Meridian.Cut) : Prop where
  metric : ∀ t ∈ heights, (u.data t).φ = y.g.φ t
  derivative : ∀ t ∈ strip, (u.data t).φ₁ = y.g.φ₁ t
  drift : ∀ t ∈ strip, y.r.j t * y.p.p t = (u.data (y.r.F t)).P (y.r.F t)
  left : y.r.F (-1) = -1
  right : y.r.F 1 = 1

end Zonal
open Zonal

abbrev Axes := Inputs → Angles

/-- This recording only concerns the actual input field. It need
not hold for the other arguments of the linearized operators. -/
def RecordedAngles (k : ℕ) (F : Inputs → Cap) (U : Cuts) (Y : Axes)
    (z : Coeff) (r d : ℝ) :=
  ∀ v c, inputs v c ∈ domain z r d →
    (Y (inputs v c)).Recorded k v (F (inputs v c)).charts ∧
    (Y (inputs v c)).OnCut (U (inputs v c))

def Physical (l : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions) (Y : Axes)
    (u : Twist) (z : Coeff) (r d : ℝ) : Prop :=
  (∃ v c, ‖v-z‖ ≤ r ∧ ‖c‖ ≤ d ∧ ExactCut F U G v c ∧
    (Y (inputs v c)).OnCut (U (inputs v c)) ∧
    BijOn (Y (inputs v c)).r.F heights heights ∧ (Y (inputs v c)).Marked l u) ∧
  (∃ c, ‖c‖ ≤ d ∧ ExactCut F U G z c ∧
    (Y (inputs z c)).OnCut (U (inputs z c)) ∧
    BijOn (Y (inputs z c)).r.F heights heights ∧ EqOn (Y (inputs z c)).z.b u.b heights)

variable {k l : ℕ} {F : Inputs → Cap} {U : Cuts} {G : Expansions} {Y : Axes}
    {u : Twist} {z : Coeff} {r d L M : ℝ}

theorem BothExact.physical (h : BothExact (l/2) F U G z r d)
    (hu : Target k z u) (ha : RecordedAngles k F U Y z r d) : Physical l F U G Y u z r d := by
  obtain ⟨⟨v,c,hv,hc,he,hp⟩,⟨b,hb,hb'⟩⟩ := h
  have hr : ‖z-z‖ ≤ r := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans hv
  obtain ⟨hx,ux⟩ := ha _ _ (inputs_mem.mpr ⟨hv,hc⟩)
  obtain ⟨hy,uy⟩ := ha _ _ (inputs_mem.mpr ⟨hr,hb⟩)
  exact ⟨⟨v,c,hv,hc,he,ux,hx.change.bijective ux.left ux.right,(hx.prescriptions l hu).mp hp⟩,
    ⟨b,hb,hb',uy,hy.change.bijective uy.left uy.right,hy.conformal hu⟩⟩

/-- At every sufficiently small radius, then every sufficiently
small positive amplitude, exact equality is proved for both
prescriptions, without identifying their witnesses. -/
theorem physical_fixed_points {F : Family} {U : ℝ → ℝ → Cuts}
    {G : ℝ → ℝ → Expansions} {Y : ℝ → ℝ → Axes}
    (hu : Target k z u) (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (H : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      GeometricData k (l/2) (F d ε) (U d ε) (G d ε) z r d L M ε ∧
      RecordedAngles k (F d ε) (U d ε) (Y d ε) (ε • z) (r*ε) d)
    (A : RayLimits F z r) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Physical l (F d ε) (U d ε) (G d ε) (Y d ε) (u.scale ε) (ε • z) (r*ε) d := by
  have hB := geometric_fixed_points hr hL hM (H.mono fun _ hd => hd.mono fun _ he => he.1) A
  filter_upwards [H,hB] with d hd hb
  filter_upwards [hd,hb] with ε he h
  exact h.physical (hu.scale ε) he.2

end Vacuum.Fixed
