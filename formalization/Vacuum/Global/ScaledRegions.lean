module

public import Vacuum.Global.ScaleBand
public import Vacuum.Global.ReferenceExit

/-!
# Compact exhaustion from the old, central and outer regions (MS-R3)

The fixed centre event p(δ) is arbitrary. We derive a uniform lower
bound for v on all points outside its future, then a lower bound for
−u, including simultaneous approaches to −u = 0 and x = 1. No causal
limit-curve or geodesic-normalization hypothesis at infinity is used.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {X I B : Type*} [TopologicalSpace X] [TopologicalSpace B]

/-- Unscaled v agrees on the spatial join. χ = −u has common units in
the second and third regions. T and Ω use the outer chart normalization.
The subsets need not be disjoint. The old subset includes the spatial
face. The hypotheses about rays concern their local equation and their
available continuations, not the size of a recovered exit scale. -/
structure ScaledRegions (A : Ambient X I) (a : X → B) (p : ℝ → X) (t₀ : ℝ) (T Ω : X → ℝ) where
  centre : A.Centre p t₀
  old : Set X
  core : Set X
  far : Set X
  cover : ∀ x, x ∈ old ∨ x ∈ core ∨ x ∈ far
  v : X → ℝ
  χ : X → ℝ
  V : ℝ
  bound : 0 < V
  scales : ∀ x ∈ core, 0 < v x ∧ v x ≤ V ∧ 0 < χ x
  cut : ℝ
  margin : 0 < cut
  C : ℝ
  clock : 0 < C
  outgoing : ∀ x ∈ old, v x ≤ cut →
    ∃ r : ℝ, 0 < r ∧ r ≤ C * v x ∧ A.Link (p r) x
  incoming : ∀ x ∈ core, v x ≤ cut → ∃ y ∈ old, v y = v x ∧ A.Link y x
  central : ∀ x ∈ core, 2 * χ x ≤ v x →
    ∃ h lo, h (v x) = χ x ∧ CentralRay h lo (v x) ∧
      (0 < lo → 2 * h lo = lo ∧ ∃ y ∈ core, v y = lo ∧ A.Link y x)
  drift : ℝ
  nonneg : 0 ≤ drift
  join : ∀ x ∈ far, χ x ≤ cut →
    ∃ y ∈ core, A.Link y x ∧ ∃ (h : ℝ → ℝ) (b : ℝ),
      0 ≤ b ∧ b ≤ 1 ∧ h 0 = χ y ∧ h b = χ x ∧
      ∀ s ∈ Icc (0 : ℝ) b, 0 < h s ∧ ∃ r, HasDerivAt h r s ∧ |r| ≤ drift * h s
  frame : ∀ d : ℝ, 0 < d → ∃ M, ∀ x ∈ far, d ≤ χ x → A.Outer T Ω M x
  old_compact : ∀ d : ℝ, 0 < d → ∃ K : Set B, IsCompact K ∧ ∀ x ∈ old, d ≤ v x → a x ∈ K
  core_compact : ∀ d e : ℝ, 0 < d → 0 < e → ∃ K : Set B, IsCompact K ∧
    ∀ x ∈ core, d ≤ v x → e ≤ χ x → a x ∈ K
  far_compact : ∀ e ε : ℝ, 0 < e → 0 < ε → ∃ K : Set B, IsCompact K ∧
    ∀ x ∈ far, e ≤ χ x → ε ≤ Ω x → a x ∈ K

namespace ScaledRegions
variable {A : Ambient X I} {a : X → B} {p : ℝ → X} {t₀ : ℝ} {T Ω : X → ℝ}
  (S : A.ScaledRegions a p t₀ T Ω) {δ : ℝ}

def vMin (δ : ℝ) := min S.cut (δ / S.C)

def coreMin (δ : ℝ) := min (S.vMin δ / 2) (min 1 ((S.vMin δ)^3 / (4*S.V)))

def farMin (δ : ℝ) := min S.cut (S.coreMin δ / Real.exp S.drift)

theorem vMin_pos (hδ : 0 < δ) : 0 < S.vMin δ :=
  lt_min S.margin (div_pos hδ S.clock)

theorem coreMin_pos (hδ : 0 < δ) : 0 < S.coreMin δ :=
  lt_min (half_pos (S.vMin_pos hδ)) (lt_min zero_lt_one
    (div_pos (pow_pos (S.vMin_pos hδ) _) (mul_pos (by norm_num) S.bound)))

theorem farMin_pos (hδ : 0 < δ) : 0 < S.farMin δ :=
  lt_min S.margin (div_pos (S.coreMin_pos hδ) (Real.exp_pos _))

theorem old_bound (hδ : δ ∈ Ioc (0 : ℝ) t₀) (x : X) (hx : x ∈ S.old)
    (hno : ¬ A.Link (p δ) x) : S.vMin δ ≤ S.v x := by
  by_contra! hsmall
  have h₁ := hsmall.trans_le (min_le_left _ _)
  have h₂ := hsmall.trans_le (min_le_right _ _)
  obtain ⟨r,hr,hr',hlink⟩ := S.outgoing x hx h₁.le
  have hrd : r ≤ δ := hr'.trans (by rw [mul_comm]; exact ((lt_div_iff₀ S.clock).mp h₂).le)
  exact hno (.trans (S.centre.2 _ _ hr hrd hδ.2) hlink)

theorem core_v (hδ : δ ∈ Ioc (0 : ℝ) t₀) (x : X) (hx : x ∈ S.core)
    (hno : ¬ A.Link (p δ) x) : S.vMin δ ≤ S.v x := by
  by_contra! hsmall
  obtain ⟨y,hy,hv,hlink⟩ := S.incoming x hx (hsmall.le.trans (min_le_left _ _))
  exact (not_le.mpr hsmall) (hv ▸ S.old_bound hδ y hy fun h => hno (.trans h hlink))

theorem core_chi (hδ : δ ∈ Ioc (0 : ℝ) t₀) (x : X) (hx : x ∈ S.core)
    (hno : ¬ A.Link (p δ) x) : S.coreMin δ ≤ S.χ x := by
  by_cases hlarge : 2 * S.χ x ≤ S.v x
  · obtain ⟨h,lo,hx',hray,hend⟩ := S.central x hx hlarge
    obtain ⟨hc,y,hy,hyv,hlink⟩ := hend hray.positive
    have hb := (hray.crossing (fun _ => hc)).2.2
    rw [hx'] at hb
    have hv : S.vMin δ ≤ lo := hyv ▸ S.core_v hδ y hy (fun h => hno (.trans h hlink))
    obtain ⟨_,hV,hχ⟩ := S.scales x hx
    have hcube := pow_le_pow_left₀ (S.vMin_pos hδ.1).le hv 3
    have hupper : (S.vMin δ)^3 / (4*S.V) ≤ S.χ x ^ 2 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) S.bound),mul_comm (S.χ x ^ 2)]
      exact (hcube.trans hb).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV (by norm_num)) (sq_nonneg _))
    apply min_le_of_right_le
    rcases le_total (S.χ x) 1 with h|h
    · exact min_le_of_right_le (hupper.trans (by nlinarith only [h,hχ]))
    exact min_le_of_left_le h
  exact min_le_of_left_le (by linarith only [S.core_v hδ x hx hno,hlarge])

theorem far_chi (hδ : δ ∈ Ioc (0 : ℝ) t₀) (x : X) (hx : x ∈ S.far)
    (hno : ¬ A.Link (p δ) x) : S.farMin δ ≤ S.χ x := by
  rcases le_total (S.χ x) S.cut with hs|hs
  · obtain ⟨y,hy,hlink,h,b,h₀,h₁,ha,hb,hd⟩ := S.join x hx hs
    have hcmp := (outer_ray h₀ (by simpa using h₁) S.nonneg hd).1
    rw [ha,hb] at hcmp
    exact min_le_of_right_le ((div_le_iff₀ (Real.exp_pos _)).mpr
      ((S.core_chi hδ y hy fun hp => hno (.trans hp hlink)).trans hcmp))
  exact min_le_of_left_le hs

include S

/-- Independent control of all potential escapes. -/
theorem regions : A.EndRegions a p t₀ T Ω := by
  constructor
  · exact S.centre
  · intro δ hδ
    obtain ⟨K,hk,h₁⟩ := S.old_compact _ (S.vMin_pos hδ.1)
    obtain ⟨L,hl,h₂⟩ := S.core_compact _ _ (S.vMin_pos hδ.1) (S.coreMin_pos hδ.1)
    obtain ⟨M,h₃⟩ := S.frame _ (S.farMin_pos hδ.1)
    refine ⟨K ∪ L,max 2 (72 * M ^ 3),2,hk.union hl,?_⟩
    intro x hno
    rcases S.cover x with hx|hx|hx
    · exact Or.inl (Or.inl (h₁ x hx (S.old_bound hδ x hx hno)))
    · exact Or.inl (Or.inr (h₂ x hx (S.core_v hδ x hx hno) (S.core_chi hδ x hx hno)))
    exact Or.inr (h₃ x hx (S.far_chi hδ x hx hno)).controlled
  intro δ hδ ε hε
  obtain ⟨K,hk,h₁⟩ := S.old_compact _ (S.vMin_pos hδ.1)
  obtain ⟨L,hl,h₂⟩ := S.core_compact _ _ (S.vMin_pos hδ.1) (S.coreMin_pos hδ.1)
  obtain ⟨M,hm,h₃⟩ := S.far_compact _ _ (S.farMin_pos hδ.1) hε
  refine ⟨K ∪ L ∪ M,(hk.union hl).union hm,?_⟩
  intro x hno hxΩ
  rcases S.cover x with hx|hx|hx
  · exact Or.inl (Or.inl (h₁ x hx (S.old_bound hδ x hx hno)))
  · exact Or.inl (Or.inr (h₂ x hx (S.core_v hδ x hx hno) (S.core_chi hδ x hx hno)))
  exact Or.inr (h₃ x hx (S.far_chi hδ x hx hno) hxΩ)

end ScaledRegions
end Vacuum.Global.Ambient
