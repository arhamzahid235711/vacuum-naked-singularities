module

public import Vacuum.Global.MetricJet

/-!
# Differentiable metric maps preserve local timelike separation

A radial arc has constant proper speed. Apply the comparison bound
after pushing it by the differential. Then use the same argument
for the inverse. Only first derivatives are used.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Normal
open Geometry CoordinateData Variation

variable {M N : Lorentz} {T U : Vec → Vec} {p x y r : Vec}
  (A : Normal M T p) (B : Normal N U r)

def path (x y : Vec) := A.G.points y ∘ atPoint x

theorem path_start (hx : x ∈ A.W) (hy : y ∈ A.W) : A.path x y 0 = x :=
  (A.fixed hx hy).start

theorem path_end (hx : x ∈ A.W) (hy : y ∈ A.W) : A.path x y 1 = y :=
  (A.fixed hx hy).finish

theorem path_near {P : Vec → Prop} (h : ∀ᶠ u in 𝓝 p, P u) :
    ∀ᶠ z : Phase in 𝓝 (p,p), ∀ t ∈ Icc (0:ℝ) 1, P (A.path z.1 z.2 t) := by
  apply unit_tube (P := fun w : ℝ × Phase => P (A.G.arc w.2 w.1).1)
  intro s hs
  have hi : s ∈ Ioo (-2:ℝ) 2 := Icc_subset_Ioo (by norm_num) (by norm_num) hs
  have ht : Tendsto (fun w : ℝ × Phase => (A.G.arc w.2 w.1).1)
      (𝓝 (s,p,p)) (𝓝 p) := by
    simpa only [A.G.arc_rest hi] using (A.G.arc_regular hi).fst.continuousAt.tendsto
  exact ht.eventually h

theorem transfer {f : Vec → Vec} {c : ℝ} (hx : x ∈ A.W) (hy : y ∈ A.W)
    (ht : A.Timelike x y) (hc : c^2 = A.S x y)
    (hf : ∀ t ∈ Icc (0:ℝ) 1,
      MetricJet (orientedData M T) (orientedData N U) f (A.path x y t) ∧
      f (A.path x y t) ∈ B.W) : B.Timed (f ∘ A.path x y) c := by
  intro t h
  let v := A.G.velocities y (t,x)
  have hh := A.fixed hx hy
  have ha := hh.along t h
  have hd : HasDerivAt (A.path x y) v t := by
    have hd' := time_derivative ha.diff
    rwa [ha.deriv.self_of_nhds] at hd'
  have hu := (hf t h).1
  refine ⟨(hf t h).2,_,hu.diff.hasFDerivAt.comp_hasDerivAt t hd,
    hu.push (hh.timelike A.oriented (branch_positive.mpr ht) t h),?_⟩
  exact (hu.metric v v).symm.trans ((hh.constant h).trans (congrArg Neg.neg hc.symm))

theorem forward {f : Vec → Vec} (h₀ : f p = r)
    (h : ∀ᶠ z in 𝓝 p, MetricJet (orientedData M T) (orientedData N U) f z) :
    ∀ᶠ z : Phase in 𝓝 (p,p), A.Timelike z.1 z.2 →
      B.Timelike (f z.1) (f z.2) ∧ A.S z.1 z.2 ≤ B.S (f z.1) (f z.2) := by
  have hh := h.and (h.self_of_nhds.diff.continuousAt.eventually
    (B.openW.eventually_mem (h₀.symm ▸ B.center)))
  filter_upwards [prod_mem_nhds A.around A.around,A.path_near hh] with z hz ht ht'
  have hp : 0 < A.S z.1 z.2 := neg_pos.mpr ht'.1
  have he := (A.transfer B hz.1 hz.2 ht' (Real.sq_sqrt hp.le) ht).separation
    (Real.sqrt_pos.mpr hp)
  rwa [Function.comp_apply,Function.comp_apply,A.path_start hz.1 hz.2,
    A.path_end hz.1 hz.2,Real.sq_sqrt hp.le] at he

theorem same {F : OpenPartialHomeomorph Vec Vec} (h₀ : F p = r) (hp : p ∈ F.source)
    (h : ∀ᶠ z in 𝓝 p, MetricJet (orientedData M T) (orientedData N U) F z) :
    ∀ᶠ z : Phase in 𝓝 (p,p), A.Timelike z.1 z.2 →
      A.S z.1 z.2 = B.S (F z.1) (F z.2) := by
  have hi := MetricJet.inverse_near h hp
  have hm : F.symm r = p := by rw [← h₀,F.left_inv hp]
  rw [h₀] at hi
  have hb := B.forward A hm hi
  have hf := F.continuousAt hp
  have ht := (hf.comp (x := (p,p)) continuousAt_fst).prodMk
    (hf.comp (x := (p,p)) continuousAt_snd)
  have ht' : Tendsto (fun z : Phase => (F z.1,F z.2)) (𝓝 (p,p)) (𝓝 (r,r)) := by
    rw [← h₀]
    exact ht.tendsto
  filter_upwards [A.forward B h₀ h,ht'.eventually hb,
    prod_mem_nhds (F.open_source.mem_nhds hp) (F.open_source.mem_nhds hp)]
    with z hz hx hs hu
  obtain ⟨h₁,h₂⟩ := hz hu
  have h₃ := (hx h₁).2
  change B.S (F z.1) (F z.2) ≤ A.S (F.symm (F z.1)) (F.symm (F z.2)) at h₃
  rw [F.left_inv hs.1,F.left_inv hs.2] at h₃
  exact le_antisymm h₂ h₃

end Vacuum.Global.Normal
