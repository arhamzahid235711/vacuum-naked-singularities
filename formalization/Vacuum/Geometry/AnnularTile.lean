module

public import Vacuum.Geometry.FrameEntries
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Application to the cap extractor on each regular signed tile,
including all ordinary U1 and physical frame jets through the closed
angular boundary. Only the two high measurements are used. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open MeasureTheory RatioBand Round Filter Set Shell Complex
open scoped Topology

structure AnnularTail (M : ℕ → Lorentz) (E : ℕ → Tetrad) (a b B : ℝ) (n k : ℕ) : Prop where
  left : -1 ≤ a
  lower : a ≤ -(1/2)
  upper : 0 ≤ b
  right : b ≤ 1/3
  order : k+6 ≤ n
  nonneg : 0 ≤ B
  small : 32*B ≤ U1.threshold (k+1)
  high : ∀ᶠ j in atTop, SmoothPiece (M j) (E j) n (RatioBand.strip a b) ∧
    (M j).IsVacuum ∧ (∀ y ∈ RatioBand.strip a b, ∀ᶠ z in 𝓝 y, E j 0 z = axis 0) ∧
    (∫ x in RatioBand.strip a b, curvatureSum n (W (M j) (E j)) x) ≤ B^2 ∧
    Attains (RatioBand.strip a b) (geometrySum n (M j) (E j)) (B^2)

namespace AnnularTail

variable {M : ℕ → Lorentz} {E : ℕ → Tetrad} {a b B : ℝ} {n k : ℕ}
  {K V : Set Vec} (s : AnnularTail M E a b B n k)

include s

theorem size : B ≤ U1.threshold (k+1) := by linarith only [s.nonneg,s.small]

theorem crossing (ho : IsOpen V) (hv : V ⊆ RatioBand.strip a b)
    (t : U1) (L : ℂ →L[ℝ] ℝ) :
    Cap.Patch true k (fun j => L ∘ t.value (M j) (E j)) V :=
  t.extract L ho hv s.left s.lower s.upper s.right s.order s.nonneg s.size s.high

variable (hc : IsCompact K) (hs : K ⊆ RatioBand.strip a b) (hx : ∀ x ∈ K, x 0 ≠ 0)

include hs hx

theorem lower_area : ∀ᶠ j in atTop, ∀ x ∈ K, 1/128 ≤ Spin.cross (E j) x := by
  have hh := U1.threshold_le (k+1) (by linarith only [s.nonneg] : 0 ≤ 32*B) s.small
  filter_upwards [s.high] with j hj x h
  obtain ⟨hm,hv,hf,_,hg⟩ := hj
  have hh' := hm.annular_chart hv hf
  have he := geometry_sobolev hh' hg (by linarith only [s.lower,s.upper])
    (k:=k+3) s.order (hs h) (hx _ h)
  have hp : GeometrySmall (k+3) (M j) (E j) x (1/32) := by
    refine ⟨(hh' _ (hs h) (hx _ h)).annulus,by norm_num,he.trans ?_⟩
    change geometryCost (k+3) * (32*B)^2 ≤ 1 at hh
    linarith only [hh]
  exact hp.area_min

include hc

theorem fields (t : U1) (L : ℂ →L[ℝ] ℝ) :
    Ordinary (k+1) (fun j => L ∘ t.value (M j) (E j)) K := by
  apply ordinary_of_sumSq L hc hx
  · filter_upwards [s.high] with j hj x h
    exact t.regular ((hj.1.reserve (hs h)).weaken (show k ≤ n by have := s.order; omega))
  obtain ⟨A,_,he⟩ := t.absolute (k+1)
  refine ⟨A,?_⟩
  filter_upwards [s.high] with j hj x h
  obtain ⟨hm,hv,hf,hw,hg⟩ := hj
  exact (he hm hv hf s.left s.lower s.upper s.right s.order hw hg s.nonneg s.size _ (hs h)).1

theorem frame (i j : Slot) :
    Ordinary (k+1) (fun p x => E p i x j) K := by
  fin_cases i
  · apply (Ordinary.constant (axis 0 j)).congr
    filter_upwards [s.high] with p hp x h
    exact (hp.2.2.1 x (hs h)).mono fun _ hy => congrFun hy j
  · exact s.fields hc hs hx (.shift j) reCLM
  · exact s.fields hc hs hx (.screen j) reCLM
  · exact s.fields hc hs hx (.screen j) imCLM

theorem metric (i j : Slot) :
    Ordinary (k+1) (fun p => Cap.entry (M p) i j) K := by
  apply Resolve.entries (s.frame hc hs hx) (s.lower_area hs hx)
  filter_upwards [s.high] with p hp x h
  exact ⟨hp.1.chart x (hs h),hp.2.2.1 _ (hs h)⟩

theorem tile (ho : IsOpen V) (hv : V ⊆ K) (hk : 2 ≤ k) :
    Cap.Tile M V k := by
  refine ⟨hk,s.high.mono (fun _ hj => hv.trans (hs.trans hj.1.domain)),
    s.high.mono (fun _ hj => hj.2.1),?_,fun i j => (s.metric hc hs hx i j).patch ho hv⟩
  apply Resolve.bounded (fun i j => (s.frame hc hs hx i j).restrict hv)
  exact s.high.mono fun _ hj _ h => hj.1.chart _ (hs (hv h))

end AnnularTail

end Vacuum.Geometry.Spin.Spherical.Calc
