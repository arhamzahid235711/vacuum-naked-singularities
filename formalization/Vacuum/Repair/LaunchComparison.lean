module

public import Vacuum.Repair.ShellGap

/-!
# Lipschitz estimates for charts chosen independently, by uniqueness on common diamonds
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {M M' N N' : Lorentz} {x : Vec} {A B : Data} {n m l : ℕ}
    {T R τ b δ C e d e' : ℝ} {V : Data → Lorentz}

lemma jets_agree {f g : Scalar4} (h : f =ᶠ[𝓝 x] g) (v : List Four) :
    Cap.jet v f =ᶠ[𝓝 x] Cap.jet v g := by
  induction v with
  | nil => exact h
  | cons i v ih => exact P_agree i ih

lemma Jets.congr (h : Jets n e M N x) (hm : M.g =ᶠ[𝓝 x] M'.g)
    (hn : N.g =ᶠ[𝓝 x] N'.g) : Jets n e M' N' x := by
  intro i j v hv
  have he : metricDelta M N i j =ᶠ[𝓝 x] metricDelta M' N' i j := by
    filter_upwards [hm,hn] with y hm' hn'
    simp only [metricDelta,Pi.sub_apply,ge,hm',hn']
  rw [← (jets_agree he v).eq_of_nhds]
  exact h i j v hv

lemma Realized.unique_near (h : Realized m T R e A M) (k : Realized l T R d A N)
    (hx : x ∈ diamond T 0 R) : M.g =ᶠ[𝓝 x] N.g := by
  filter_upwards [(diamond_open ..).mem_nhds hx] with y hy
  obtain ⟨z,rfl⟩ := pack.surjective y
  exact h.unique k (h.domain.symm ▸ hy) (k.domain.symm ▸ hy)

lemma LaunchMap.compare (h : LaunchMap n T R τ b δ C V)
    (ha : Ready n R δ A) (hb : Ready n R δ B)
    (hm : Realized m T R e A M) (hn : Realized l T R e' B N)
    (hd : 0 ≤ d) (hg : GapData (n+7) R d A B)
    (hR : b + 2*τ < R) (hT : τ < T)
    {z : Event} (ht : |z.1| ≤ τ) (hx : ‖z.2‖ ≤ b) :
    Jets n (C*d) M N (pack z) := by
  have hz : pack z ∈ diamond T 0 R := by
    rw [pack_diamond,sub_zero]
    exact ⟨ht.trans_lt hT,by linarith⟩
  have hh := h.continuity A B ha.size hb.size d hd hg z ht hx
  exact hh.congr ((h.realizes _ h.radius.le le_rfl A ha).unique_near hm hz)
    ((h.realizes _ h.radius.le le_rfl B hb).unique_near hn hz)

lemma Ready.mono (h : Ready n R e A) (he : e ≤ δ) : Ready n R δ A :=
  ⟨h.size.mono he,h.constraints⟩

theorem annular_comparison (hn : 2 ≤ n) :
    ∃ δ > (0:ℝ), ∃ K > (0:ℝ), ∀ α d a b L C C' D A B,
      SpatialRepair (n+6) α d a L C D A → SpatialRepair (n+6) α d b L C' D B →
      0 < a → 0 < b → 0 ≤ C → C ≤ δ → 0 ≤ C' → C' ≤ δ →
      ∀ r, 4*a ≤ r → 4*b ≤ r → r < L/2 → ∀ p, ‖p‖ = 1 →
      ∀ m l e e' M N, Realized m 1 (3/16) e (zoom r p A) M →
      Realized l 1 (3/16) e' (zoom r p B) N →
      ∀ z : Event, |z.1| ≤ 1/100 → ‖z.2‖ ≤ 1/8 →
      Jets n (K*(C*(a/r)^d + C'*(b/r)^d)) M N (pack z) := by
  obtain ⟨δ,K,V,h⟩ := uniform_launch (m:=n) (b:=1/8) (τ:=1/100) (T:=1)
    (R:=3/16) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨δ,h.radius,K,h.cost,?_⟩
  intro α d a b L C C' D A B hu hv ha hb hc hc' hk hk' r hr hr' hrL p hp m l e e' M N hm hl
  have h₁ := (ready_annular hu ha (by linarith : a ≤ r) hrL hp).mono hc'
  have h₂ := (ready_annular hv hb (by linarith : b ≤ r) hrL hp).mono hk'
  have hr₀ : 0 < r := by linarith
  exact fun z ht hx => h.compare h₁ h₂ hm hl (by positivity)
    (shell_gap hu hv hp hr hr' hrL) (by norm_num) (by norm_num) ht hx

end Einstein
end Vacuum.Repair
