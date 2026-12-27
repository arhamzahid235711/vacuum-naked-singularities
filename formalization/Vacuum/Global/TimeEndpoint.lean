module

public import Vacuum.Global.TimeVariation

/-!
# Endpoints of causal curves on compact temporal portions

The parameter may run over an arbitrary ordered set. A past filter
approaches its lower end. A distance estimate by the total time
variation gives a genuine limit, not just an accumulation point.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

/-- The filter follows the curve towards its past end. This makes
both finite and infinite initial parameter values possible. -/
structure PastFilter {J : Type*} [Preorder J] (l : Filter J) (U : Set J) : Prop where
  inside : ∀ᶠ t in l, t ∈ U
  before : ∀ s ∈ U, ∀ᶠ t in l, t ≤ s

namespace PastFilter

theorem right {a b : ℝ} (hab : a < b) : PastFilter (𝓝[>] a) (Ioc a b) :=
  ⟨Ioc_mem_nhdsGT hab,fun _ hs => Eventually.mono (Ioc_mem_nhdsGT hs.1) (fun _ ht => ht.2)⟩

theorem infinite (b : ℝ) : PastFilter atBot (Iic b) :=
  ⟨eventually_le_atBot _,fun _ _ => eventually_le_atBot _⟩

variable {J X : Type*} [LinearOrder J] [MetricSpace X] {l : Filter J} [NeBot l]
    {U : Set J} {γ : J → X} {T : J → ℝ} {B : ℝ} (h : PastFilter l U)
include h

theorem cauchy (hb : 0 < B) (ht : BddBelow (T '' U))
    (hd : ∀ a ∈ U, ∀ b ∈ U, a ≤ b → dist (γ a) (γ b) ≤ B * (T b - T a)) :
    Cauchy (map γ l) := by
  have hne : U.Nonempty := h.inside.exists
  have hmono : MonotoneOn T U := by
    intro x hx y hy hxy
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (dist_nonneg.trans (hd x hx y hy hxy)) hb)
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  let m := sInf (T '' U)
  obtain ⟨_,⟨s,hs,rfl⟩,hsmall⟩ := exists_lt_of_csInf_lt (hne.image T)
    (show m < m + ε/B by have := div_pos he hb; linarith)
  let D := U ∩ Iic s
  have hD : D ∈ l := h.inside.and (h.before _ hs)
  have bound (x : J) (hx : x ∈ D) (y : J) (hy : y ∈ D) (hxy : x ≤ y) :
      dist (γ x) (γ y) < ε := by
    have hm : m ≤ T x := csInf_le ht (mem_image_of_mem _ hx.1)
    have hle := hmono hy.1 hs hy.2
    have hr : T y - T x < ε/B := by linarith only [hm,hle,hsmall]
    exact (hd _ hx.1 _ hy.1 hxy).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ hb).mp hr)
  refine ⟨γ '' D, image_mem_map hD,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (le_total x y).elim (bound x hx y hy)
    (fun he => (dist_comm _ _).trans_lt (bound y hy x hx he))

theorem endpoint {K : Set X} (hK : IsCompact K) (hv : MapsTo γ U K)
    (hb : 0 < B) (ht : BddBelow (T '' U))
    (hd : ∀ a ∈ U, ∀ b ∈ U, a ≤ b → dist (γ a) (γ b) ≤ B * (T b - T a)) :
    ∃ x ∈ K, Tendsto γ l (𝓝 x) := by
  exact hK.isComplete _ (h.cauchy hb ht hd)
    (le_principal_iff.mpr (h.inside.mono (fun _ hy => hv hy)))

end PastFilter
end Vacuum.Global
