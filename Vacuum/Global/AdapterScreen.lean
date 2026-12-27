module

public import Vacuum.Geometry.Conjugate
public import Vacuum.Global.AdapterMetric

/-!
# The normalized physical normal in the local cut language

A nonorthonormal local cut is turned into a pointwise orthonormal
screen by Gram-Schmidt. Its normalized future inward velocity is exactly
the conjugate vector computed from the original, unmodified Jacobi
fields in the local library. The conormal sign follows by differentiation.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

namespace ScreenBasis
variable {g : Bilinear4} {K u v : R4}

def unit (g : Bilinear4) (u : Vec) : Vec := (Real.sqrt (g u u))⁻¹ • u
def adjust (g : Bilinear4) (u v : Vec) : Vec := v - (g u v / g u u) • u

theorem unit_pair (g : Bilinear4) (u w : Vec) :
    g (unit g u) w = (Real.sqrt (g u u))⁻¹ * g u w := by
  rw [unit,map_smul]; rfl

theorem unit_iff (hu : 0 < g u u) (w : Vec) :
    g (unit g u) w = 0 ↔ g u w = 0 := by
  rw [unit_pair,mul_eq_zero]
  exact or_iff_right (inv_ne_zero (Real.sqrt_pos.mpr hu).ne')

theorem unit_self (hu : 0 < g u u) : g (unit g u) (unit g u) = 1 := by
  rw [unit_pair,unit,map_smul,smul_eq_mul]
  have hs := Real.sqrt_pos.mpr hu
  field_simp
  nlinarith [Real.sq_sqrt hu.le]

theorem adjust_ortho (hu : 0 < g u u) (v : Vec) : g u (adjust g u v) = 0 := by
  rw [adjust,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hu.ne',sub_self]

theorem adjust_pair (g : Bilinear4) (u v w : Vec) :
    g (adjust g u v) w = g v w - (g u v / g u u) * g u w := by
  rw [adjust,map_sub,map_smul]; rfl

theorem det_first (hs : Lorentzian g) (ho : g u K = 0) (hn : K ≠ 0)
    (hk : g K K = 0) (hd : 0 < g u u * g v v - g u v * g v u) : 0 < g u u := by
  have hne : g u u ≠ 0 := by
    intro h
    rw [h, hs.symm v u] at hd
    nlinarith only [hd,sq_nonneg (g u v)]
  exact lt_of_le_of_ne (le_of_not_gt fun h => hs.null_pair_ne h hk hn ho) hne.symm

theorem det_second (hs : Lorentzian g) (hu : 0 < g u u)
    (hd : 0 < g u u * g v v - g u v * g v u) : 0 < g (adjust g u v) (adjust g u v) := by
  rw [adjust_pair,adjust_ortho hu, mul_zero,sub_zero,adjust,map_sub,map_smul,smul_eq_mul]
  rw [hs.symm v u] at hd ⊢
  rw [div_mul_eq_mul_div,sub_pos,div_lt_iff₀ hu]
  linarith only [hd]

end ScreenBasis

open ScreenBasis
variable {M : Lorentz} {x K T : Vec} {J : Fin 2 → Vec}
  (s : M.IsScreen x K J) (hp : 0 < (M.gram x J).det) (ht : M.g x T T < 0)
  (hf : M.g x T K < 0)

include s hp in
theorem screen_pos : 0 < M.g x (J 0) (J 0) ∧
    0 < M.g x (adjust (M.g x) (J 0) (J 1)) (adjust (M.g x) (J 0) (J 1)) := by
  rw [Matrix.det_fin_two] at hp
  unfold Lorentz.gram at hp
  have hs := lorentz_signature M s.at_point
  have hu := det_first hs (s.orth 0) s.nz s.null hp
  exact ⟨hu,det_second hs hu hp⟩

def adaptScreen : NullScreen (M.g x) T where
  L := K
  e₁ := unit (M.g x) (J 0)
  e₂ := unit (M.g x) (adjust (M.g x) (J 0) (J 1))
  signature := lorentz_signature M s.at_point
  orientation := ht
  outgoing := ⟨s.null,hf⟩
  L₁ := by
    rw [M.g_symm s.at_point,unit_iff (screen_pos s hp).1]
    exact s.orth _
  L₂ := by
    rw [M.g_symm s.at_point,unit_iff (screen_pos s hp).2,adjust_pair,s.orth,s.orth]
    ring
  g₁ := unit_self (screen_pos s hp).1
  g₂ := unit_self (screen_pos s hp).2
  g₁₂ := by
    rw [unit_pair]
    simp [unit,adjust_ortho (screen_pos s hp).1]

include s hp ht hf

theorem adapt_partner : M.IsPartner x K (adaptScreen s hp ht hf).normal J := by
  let n := (adaptScreen s hp ht hf).normal
  have hn := (adaptScreen s hp ht hf).is_normal
  have h₁ : M.g x (J 0) n = 0 := (unit_iff (screen_pos s hp).1 n).mp hn.first
  have h₂ := (unit_iff (screen_pos s hp).2 n).mp hn.second
  rw [adjust_pair,h₁,mul_zero,sub_zero] at h₂
  refine ⟨hn.scale,hn.null.1,?_⟩
  intro i
  fin_cases i
  · exact h₁
  exact h₂

theorem adapt_normal : (adaptScreen s hp ht hf).normal = M.conjugate x K J :=
  s.partner_unique (adapt_partner s hp ht hf) s.conjugate_partner

theorem conjugate_future : FutureNull (M.g x) T (M.conjugate x K J) := by
  rw [← adapt_normal s hp ht hf]
  exact (adaptScreen s hp ht hf).is_normal.null


omit hp ht hf in
/-- A conormal annihilating the three geometric tangent vectors is a
multiple of the lowered outgoing generator. -/
theorem screen_conormal {ℓ : Covec} (hK : ℓ K = 0) (hJ : ∀ i, ℓ (J i) = 0)
    (w : Vec) : ℓ w = -M.g x K w / 2 * ℓ (M.conjugate x K J) := by
  have h := congrArg ℓ (s.expand s.conjugate_partner w)
  simpa [hK,Lorentz.project,hJ] using h

omit hp ht in
theorem positive_conormal {ℓ : Covec} (hK : ℓ K = 0) (hJ : ∀ i, ℓ (J i) = 0)
    (hT : 0 < ℓ T) : ∃ c > (0 : ℝ), ∀ v, ℓ v = -c * M.g x K v := by
  let n := M.conjugate x K J
  rw [screen_conormal s hK hJ T,M.g_symm s.at_point K T] at hT
  have h : 0 < ℓ n :=
    pos_of_mul_pos_right hT (div_nonneg (neg_nonneg.mpr hf.le) (by norm_num))
  refine ⟨ℓ n / 2,half_pos h,fun v => ?_⟩
  rw [screen_conormal s hK hJ v]
  unfold n
  ring

omit s hp ht hf in
/-- On an actual regular parameterized cut no conormal identity needs to
be postulated. It follows from a level-set germ and the future-side sign. -/
theorem conormal_of_level {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ : V → Vec} {k : V} {a : Fin 2 → V} {p : V} {ρ : Vec → ℝ}
    (h : M.CutAt σ k a p) (hT : M.g (σ p) T (D k σ p) < 0)
    (hρ : DifferentiableAt ℝ ρ (σ p)) (hσ : DifferentiableAt ℝ σ p)
    (he : ρ ∘ σ =ᶠ[𝓝 p] fun _ => 0) (hs : 0 < fderiv ℝ ρ (σ p) T) :
    ∃ c > (0 : ℝ), ∀ v, fderiv ℝ ρ (σ p) v = -c * M.g (σ p) (D k σ p) v := by
  have hv (b : V) : fderiv ℝ ρ (σ p) (D b σ p) = 0 := by
    have hd := D_congr he b
    rw [D_comp b hρ hσ,D_const] at hd
    exact hd
  exact positive_conormal h.screen hT (hv k) (fun i => hv (a i)) hs

end Vacuum.Global
