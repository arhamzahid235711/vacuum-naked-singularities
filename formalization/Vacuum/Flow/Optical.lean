module

public import Vacuum.Flow.Order

/-!
# Geodesics with decreasing optical coordinate

Write u = u₀ − δt. The basis change e inserts the optical component
and the three transverse coordinates into the ambient chart. The state
records transverse position and actual affine distance together with
their time derivatives. For δ = 1 this is (M2) in reversed time.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow.Optical

universe u

abbrev Symbol (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E

abbrev Phase (Y : Type u) := (Y × ℝ) × (Y × ℝ)

variable {Y E : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : (ℝ × Y) ≃L[ℝ] E} {δ a b u₀ t : ℝ}
    {Γ : ℝ → Y → Symbol E} {y : ℝ → Phase Y}

def project : Phase Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ Y ℝ).comp (ContinuousLinearMap.fst ℝ (Y × ℝ) (Y × ℝ))

def velocity (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (z : Phase Y) := e (-δ,z.2.1)

def kick (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (z : Phase Y) (G : Symbol E) :=
  e.symm (G (velocity e δ z) (velocity e δ z))

def law (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (p : Phase Y × Symbol E) : Phase Y :=
  let c := kick e δ p.1 p.2
  let B := -c.1 / δ
  (p.1.2,(-c.2 + B • p.1.2.1, B * p.1.2.2))

def equation (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (Γ : ℝ → Y → Symbol E) :=
  combine project (law e δ) Γ

theorem law_smooth (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (n : ℕ) :
    ContDiff ℝ n (law e δ) := by
  unfold law kick velocity
  dsimp only
  fun_prop

def path (e : (ℝ × Y) ≃L[ℝ] E) (u₀ δ t : ℝ) (z : Phase Y) :=
  e (u₀ - δ*t,z.1.1)

def affineTangent (e : (ℝ × Y) ≃L[ℝ] E) (δ : ℝ) (z : Phase Y) :=
  z.2.2⁻¹ • velocity e δ z

theorem acceleration (hδ : 0 < δ) (z : Phase Y) (G : Symbol E) :
    e (0,(law e δ (z,G)).2.1) =
      (- (kick e δ z G).1 / δ) • velocity e δ z - G (velocity e δ z) (velocity e δ z) := by
  let c := kick e δ z G
  have he : e c = G (velocity e δ z) (velocity e δ z) := e.apply_symm_apply _
  let B := -c.1 / δ
  change e (0,-c.2 + B • z.2.1) = B • e (-δ,z.2.1) - _
  rw [← he,← map_smul,← map_sub]
  congr 1
  ext1
  · change 0 = (-c.1 / δ) * (-δ) - c.1
    field_simp
    ring
  · exact (neg_add_eq_sub _ _)

theorem path_derivative (h : Solves (equation e δ Γ) a b y) (ht : t ∈ Icc a b) (u₀ : ℝ) :
    HasDerivWithinAt (fun t => path e u₀ δ t (y t)) (velocity e δ (y t)) (Icc a b) t := by
  have hu : HasDerivAt (fun t => u₀ - δ*t) (-δ) t := by
    simpa using (((hasDerivAt_id' t).const_mul δ).const_sub u₀)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (hu.hasDerivWithinAt.prodMk (h _ ht).fst.fst)

theorem velocity_derivative (h : Solves (equation e δ Γ) a b y)
    (hδ : 0 < δ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => velocity e δ (y t))
      ((-(kick e δ (y t) (Γ t (y t).1.1)).1 / δ) • velocity e δ (y t) -
        Γ t (y t).1.1 (velocity e δ (y t)) (velocity e δ (y t))) (Icc a b) t := by
  rw [← acceleration hδ]
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    ((hasDerivWithinAt_const t _ (-δ)).prodMk (h _ ht).snd.fst)

theorem clock_derivative (h : Solves (equation e δ Γ) a b y) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => (y t).1.2) (y t).2.2 (Icc a b) t :=
  (h _ ht).fst.snd

/-- The two multiples of the nonaffine velocity cancel. This is
parallel transport in the original chart, with time still t. -/
theorem parallel (h : Solves (equation e δ Γ) a b y) (hδ : 0 < δ)
    (ht : t ∈ Icc a b) (hj : (y t).2.2 ≠ 0) :
    HasDerivWithinAt (fun t => affineTangent e δ (y t))
      (-Γ t (y t).1.1 (velocity e δ (y t)) (affineTangent e δ (y t))) (Icc a b) t := by
  let B := -(kick e δ (y t) (Γ t (y t).1.1)).1 / δ
  have hclock : HasDerivWithinAt (fun s => (y s).2.2) (B * (y t).2.2) (Icc a b) t :=
    (h _ ht).snd.snd
  have hv := (hclock.inv hj).smul (velocity_derivative h hδ ht)
  have he : -(B * (y t).2.2) / (y t).2.2 ^ 2 = -((y t).2.2⁻¹ * B) := by field_simp
  rw [he,Pi.inv_apply,neg_smul,smul_sub,smul_smul] at hv
  rw [affineTangent,map_smul]
  convert hv using 1
  · rfl
  change _ = ((y t).2.2⁻¹*B) • velocity e δ (y t) - _ + _
  abel

end Vacuum.Flow.Optical
