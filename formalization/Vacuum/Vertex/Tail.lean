module

public import Vacuum.Optical.Straight
public import Vacuum.Flow.Closed
public import Vacuum.Band.Profile

/-!
# Optical data through infinity from two finite cuts

The formula is used only for positive compactified time. It is regular
at time one. Its use on the physical interval follows from the
differential equation, without assuming convergence of the slope.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry
open Band (Profile)

variable {ι : Type*} {l : Filter ι} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b₀ : X → Fin 2 → X} {g : Vec → Bilinear} {G : ι → Vec → Bilinear}
    {p : ℝ × X → Vec} {P : ι → ℝ × X → Vec} {z : ℝ × X} {D T : Set (ℝ × X)}
    {K : Set X} {A : Set Vec} {n : ℕ}
open Band
open Vacuum.Optical (Ray compact affine compact_affine compact_mem affine_pos)
variable {r R t α β : ℝ} {f : ℝ × X → Profile} {F : ι → ℝ × X → Profile}

abbrev Samples := ℝ × Profile × Profile

def interpolate (R : ℝ) (p : Samples) :=
  let A := 2 * p.2.2.2.2 - p.2.1.2.2
  let B := R * (p.2.1.2.2 - A)
  A + B * (1-p.1)/p.1

def recover (R : ℝ) (p : Samples) : Profile :=
  ((interpolate R p)^2 • p.2.1.2.1,p.2.1.2.1,interpolate R p)

def inputs (R : ℝ) (f : ℝ × X → Profile) (z : ℝ × X) : Samples :=
  (z.1,f (compact R,z.2),f (compact (2*R),z.2))

theorem recover_smooth (R : ℝ) {p : Samples} (ht : 0 < p.1) :
    ContDiffAt ℝ 2 (recover R) p := by
  have ha : ContDiffAt ℝ 2 (interpolate R) p := by
    unfold interpolate
    fun_prop (disch := exact ht.ne')
  exact ((ha.pow 2).smul contDiffAt_snd.fst.snd.fst).prodMk
    (contDiffAt_snd.fst.snd.fst.prodMk ha)


theorem inverse_tail (hp : 0 < R) (ht : t ∈ Ioo (compact R) 1) :
    R < Vacuum.Optical.affine t ∧ compact (Vacuum.Optical.affine t) = t := by
  have hu := (compact_mem hp).1.trans ht.1
  refine ⟨?_,compact_affine ⟨hu,ht.2⟩⟩
  apply (lt_div_iff₀ (sub_pos.mpr ht.2)).mpr
  have h := (div_lt_iff₀ (by positivity : 0 < 1+R)).mp ht.1
  nlinarith

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem interpolate_eq (hn : Normalized K f)
    (hr : r < R) {x : X} (hx : x ∈ K) (hs : (ray f x).Straight r)
    (ht : t ∈ Ioo (compact R) 1) :
    interpolate R (inputs R f (t,x)) = (f (t,x)).2.2 := by
  have hp := hs.start.trans_lt hr
  obtain ⟨hv,hu⟩ := inverse_tail hp ht
  have he := hs.difference (hr.trans hv) hr
  rw [hn.factor hx (hp.trans hv),hn.factor hx hp,hu,hs.slope_two hr] at he
  change Vacuum.Optical.affine t * (f (t,x)).2.2 - R * (f (compact R,x)).2.2 =
    (Vacuum.Optical.affine t - R) * (2 * (f (compact (2*R),x)).2.2 - (f (compact R,x)).2.2) at he
  have ht₀ := (compact_mem hp).1.trans ht.1
  have ht₁ := sub_pos.mpr ht.2
  simp only [interpolate,inputs]
  unfold Vacuum.Optical.affine at he
  field_simp at he ⊢
  linear_combination -he


omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem recover_eq (hn : Normalized K f)
    (hr : r < R) {x : X} (hx : x ∈ K) (hs : (ray f x).Straight r)
    (ht : t ∈ Ioo (compact R) 1) :
    recover R (inputs R f (t,x)) = f (t,x) := by
  have hp := hs.start.trans_lt hr
  obtain ⟨hv,hu⟩ := inverse_tail hp ht
  have he := hs.same_shape hr (hr.trans hv)
  rw [hu] at he
  have hz : (t,x) ∈ cylinder K :=
    ⟨⟨((compact_mem hp).1.trans ht.1).le,ht.2.le⟩,hx⟩
  change (f (compact R,x)).2.1 = (f (t,x)).2.1 at he
  rw [recover,interpolate_eq hn hr hx hs ht]
  simp only [inputs,he,← hn.metric _ hz]

omit [NormedSpace ℝ X] in
theorem dense_strip (h : α < β) (hk : K ⊆ closure (interior K)) :
    Icc α β ×ˢ K ⊆ closure (interior (Icc α β ×ˢ K)) := by
  rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc h.ne]
  exact prod_mono (Subset.refl _) hk

end Vacuum.Flow.Optical
