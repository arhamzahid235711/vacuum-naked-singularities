module

public import Vacuum.Global.AdapterMetric

/-!
# Affine geodesics and covariant differentiation

On the open part of a trajectory this is the ordinary covariant
derivative of the local library. At the endpoints the equations retain
the actual one-sided derivatives. Differentiated metric equality gives
the change-of-coordinate law for fields along arbitrary parameter maps.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

/-- The covariant derivative along an arbitrary map into chart coordinates. -/
def CoordinateData.cov {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : CoordinateData) (σ : V → Vec) (a : V) (Y : V → Vec) (p : V) : Vec :=
  D a Y p + H.Γ (σ p) (D a σ p) (Y p)

theorem orientedData_cov {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : Lorentz) (T : Vec → Vec) (σ : V → Vec) (a : V) (Y : V → Vec) (p : V) :
    (orientedData M T).cov σ a Y p = M.cov σ a Y p := rfl

theorem IsometryJet.cov {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H H' : CoordinateData} {Φ : R4 → R4} {σ Y : V → Vec} {p : V} (a : V)
    (h : IsometryJet H H' Φ (σ p))
    (hσ : DifferentiableAt ℝ σ p) (hY : DifferentiableAt ℝ Y p) :
    H'.cov (Φ ∘ σ) a (fun q => fderiv ℝ Φ (σ q) (Y q)) p =
      fderiv ℝ Φ (σ p) (H.cov σ a Y p) := by
  have hd := h.J_deriv.differentiableAt
  have h₁ := D_apply a (hd.comp p hσ) hY
  rw [D_comp a hd hσ] at h₁
  unfold CoordinateData.cov
  rw [D_comp a h.deriv.differentiableAt hσ,map_add,← h.connection (D a σ p) (Y p)]
  change D a (fun q => (fderiv ℝ Φ ∘ σ) q (Y q)) p + _ = _
  rw [h₁]
  unfold D
  simp only [Function.comp_apply]
  abel

/-- A first-order expression with one-sided derivatives allowed. -/
def CovariantPhase (M : Lorentz) (S : Set ℝ) (z v : ℝ → Vec) (t : ℝ) : Prop :=
  DifferentiableWithinAt ℝ z S t ∧ DifferentiableWithinAt ℝ v S t ∧
    derivWithin z S t = v t ∧
    derivWithin v S t + M.Γ (z t) (derivWithin z S t) (v t) = 0

theorem covariant_univ {M : Lorentz} {z v : ℝ → Vec} {t : ℝ} :
    CovariantPhase M univ z v t ↔
    DifferentiableAt ℝ z t ∧ DifferentiableAt ℝ v t ∧
      D (1 : ℝ) z t = v t ∧ M.cov z 1 v t = 0 := by
  simp only [CovariantPhase,differentiableWithinAt_univ,derivWithin_univ,
    Lorentz.cov,D,fderiv_apply_one_eq_deriv]

theorem covariant_iff {M : Lorentz} {H : CoordinateData} {S : Set ℝ} {z v : ℝ → Vec}
    {t : ℝ} (hΓ : M.Γ (z t) = H.Γ (z t)) (ht : UniqueDiffWithinAt ℝ S t) :
    CovariantPhase M S z v t ↔
    HasDerivWithinAt z (v t) S t ∧
      HasDerivWithinAt v (H.acceleration (z t) (v t)) S t := by
  constructor
  · rintro ⟨hz,hv,he,ha⟩
    rw [he,hΓ,add_eq_zero_iff_eq_neg] at ha
    have hd := hz.hasDerivWithinAt
    have hd' := hv.hasDerivWithinAt
    rw [he] at hd
    rw [ha] at hd'
    exact ⟨hd,hd'⟩
  rintro ⟨hz,hv⟩
  refine ⟨hz.differentiableWithinAt,hv.differentiableWithinAt,hz.derivWithin ht,?_⟩
  rw [hz.derivWithin ht,hv.derivWithin ht,hΓ,CoordinateData.acceleration,neg_add_cancel]

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {A : PhysicalAtlas X P I} {f : ℝ → P} {S : Set ℝ}

theorem local_cov {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ Y : V → Vec} {p : V} (a : V) {i : I} (hx : σ p ∈ (A.base i).target) :
    (A.lorentz i).cov σ a Y p = (A.data i).cov σ a Y p := by
  rw [Lorentz.cov,A.lorentz_symbol i hx]
  rfl

theorem geodesic_iff_covariant (hs : UniqueDiffOn ℝ S) :
    A.Geodesic S f ↔ ContinuousOn f S ∧ ∀ i t, t ∈ S → f t ∈ (A.bundle i).source →
      CovariantPhase (A.lorentz i) S (A.base i ∘ A.π ∘ f) (fun s => (A.bundle i (f s)).2) t := by
  have he (i : I) (t : ℝ) (ht : t ∈ S) (hi : f t ∈ (A.bundle i).source) :=
    covariant_iff (z := A.base i ∘ A.π ∘ f) (v := fun s => (A.bundle i (f s)).2)
      (A.lorentz_symbol i ((A.base i).map_source ((A.source i _).mp hi))) (hs t ht)
  constructor
  · exact fun h => ⟨h.cont,fun i t ht hi =>
      (he i t ht hi).mpr ⟨h.position i t ht hi,h.velocity i t ht hi⟩⟩
  rintro ⟨hc,h⟩
  exact ⟨hc,fun i t ht hi => ((he i t ht hi).mp (h i t ht hi)).1,
    fun i t ht hi => ((he i t ht hi).mp (h i t ht hi)).2⟩

end PhysicalAtlas
end Vacuum.Global
