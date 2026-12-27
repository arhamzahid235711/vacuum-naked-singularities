module

public import Vacuum.Global.EnergyCut

/-!
# A strictly local supporting cutoff

Subtract the squared coordinate distance from the level. Its differential
vanishes at the central point, so the coercive crossing persists in a
neighborhood. The final additive width is chosen after the box.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

def radiusSq (p x : Vec) := ∑ i, (x i - p i)^2

def cap (L : Vec → ℝ) (p : Vec) (δ : ℝ) (x : Vec) :=
  L x - L p - radiusSq p x + δ

variable {p : Vec} {E L : Vec → ℝ} {P : Vec → Vec}

theorem coordinate_c1 (p x : Vec) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun y : Vec => y i - p i) x :=
  ((coord i).contDiff.contDiffAt.sub contDiffAt_const)

theorem radius_c1 (p x : Vec) : ContDiffAt ℝ 1 (radiusSq p) x :=
  ContDiffAt.sum fun i _ => (coordinate_c1 p x i).pow 2

theorem radius_lower (p x : Vec) (i : Fin 4) : (x i - p i)^2 ≤ radiusSq p x :=
  Finset.single_le_sum (f := fun i => (x i - p i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem radius_deriv (p v : Vec) : D v (radiusSq p) p = 0 := by
  have hd (i) := D_square v (coordinate_c1 p p i)
  have hc (i) := (coordinate_c1 p p i).pow 2
  unfold radiusSq
  rw [D_total _ hc]
  exact Finset.sum_eq_zero fun i _ => by simpa using hd i

theorem radius_small (h : Estimate L E P p) :
    (fun x => D (P x) (radiusSq p) x) =o[𝓝 p] E := by
  have hi (i) := coeffo (D_cont (X := id) (radius_c1 p p) continuousAt_id
    (continuousAt_const (y := axis i))) (radius_deriv _ _) (isBigO_pi.mp h.bounded i)
  apply (sumo hi).congr_left
  intro x
  rw [D_expand x (radiusSq p) (P x)]
  simp only [id_eq,mul_comm]

theorem cap_center (L : Vec → ℝ) (p : Vec) (δ : ℝ) : cap L p δ p = δ := by
  simp [cap,radiusSq]

theorem cap_c1 {x : Vec} (h : ContDiffAt ℝ 1 L x) (p : Vec) (δ : ℝ) :
    ContDiffAt ℝ 1 (cap L p δ) x :=
  ((h.sub contDiffAt_const).sub (radius_c1 p x)).add contDiffAt_const

theorem D_cap {x : Vec} (h : ContDiffAt ℝ 1 L x) (p v : Vec) (δ : ℝ) :
    D v (cap L p δ) x = D v L x - D v (radiusSq p) x := by
  have h₁ := (h.differentiableAt one_ne_zero).fun_sub (differentiableAt_const (L p))
  have h₂ := (radius_c1 p x).differentiableAt one_ne_zero
  unfold cap
  rw [D_add v (h₁.fun_sub h₂) (differentiableAt_const δ),D_sub v h₁ h₂,
    D_sub v (h.differentiableAt one_ne_zero) (differentiableAt_const _),D_const,D_const,
    sub_zero,add_zero]

theorem Estimate.prepare (h : Estimate L E P p)
    (hs : ∀ᶠ x in 𝓝 p, L p < L x → E x = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ x in 𝓝 p,
      (L p < L x → P x = 0) ∧ ∀ δ ≤ η,
        ContDiffAt ℝ 1 (weighted (cap L p δ) P) x ∧
        divergence (weighted (cap L p δ) P) x ≤ 0 ∧
        (0 < cap L p δ x → divergence (weighted (cap L p δ) P) x = 0 → E x = 0) := by
  obtain ⟨c,hc,hcross⟩ := h.crossing
  obtain ⟨C,hC,hdiv⟩ := h.div.exists_pos
  obtain ⟨K,hb⟩ := h.bounded.bound
  let η := (c / 4) / C
  have hη : 0 < η := by unfold η; positivity
  have hk : cap L p 0 p < η := (cap_center L p 0).trans_lt hη
  have hnear := ((cap_c1 h.level p 0).continuousAt.eventually (eventually_lt_nhds hk))
  have hhalf : 0 < c/2 := by positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [h.level.eventually (by norm_num),h.regular.eventually (by norm_num),hs,hb,
    hcross,hdiv.bound,hnear,(radius_small h).def hhalf] with x hl hp hs' hb' hc' hd' hu ht
  constructor
  · intro hx
    rw [hs' hx,norm_zero,mul_zero] at hb'
    exact norm_le_zero_iff.mp hb'
  intro δ hδ
  have he := h.nonneg x
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg he] at hd' ht
  have hd := (le_abs_self _).trans hd'
  have hc₁ : D (P x) (cap L p δ) x ≤ -(c/2) * E x := by
    rw [D_cap hl]
    linarith only [hc',(abs_le.mp ht).1]
  have hu' : C * cap L p δ x ≤ c / 2 := by
    have hu'' : cap L p δ x ≤ η + η := by unfold cap at *; linarith only [hu,hδ]
    have heq : C * η = c / 4 := mul_div_cancel₀ _ hC.ne'
    linarith only [mul_le_mul_of_nonneg_left hu'' hC.le,heq]
  exact ⟨weighted_c1 (cap_c1 hl p δ) hp,
    weighted_sign hhalf he (cap_c1 hl p δ) hp hd hc₁ hu'⟩

end Vacuum.Global.Restart
