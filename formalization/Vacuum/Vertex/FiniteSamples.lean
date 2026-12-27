module

public import Vacuum.Vertex.Tail

/-!
# Convergence on the entire compactified tail

No limit at infinity is assumed. The coefficients come from two sections
in a fixed regular slab, common to all sufficiently late members.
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

def cap (K : Set X) (R : ℝ) := Icc (compact R) 1 ×ˢ K

def sample (s : ℝ) (f : ℝ × X → Profile) (x : X) := f (compact s,x)

def Cuts (l : Filter ι) (K : Set X) (s : ℝ) (F : ι → ℝ × X → Profile)
    (f : ℝ × X → Profile) :=
  Data l K 2 (fun i => sample s (F i)) (sample s f)

theorem sampled_cuts (h : Data l T 2 F f) (ht : IsCompact T) (hk : IsCompact K)
    (hm : ∀ x ∈ K, (compact R,x) ∈ T) : Cuts l K R F f :=
  h.fixed (r := fun x => (compact R,x)) ht hk (fun _ hx => hm _ hx)
    (fun _ _ => contDiffAt_const.prodMk contDiffAt_id)

theorem Cuts.raised (h : Cuts l K t F f) (hk : IsCompact K) (R : ℝ) :
    Data l (cap K R) 2 (fun i z => sample t (F i) z.2) (fun z => sample t f z.2) := by
  unfold Cuts at h
  exact h.fixed (r := Prod.snd) hk (isCompact_Icc.prod hk) (fun _ hz => hz.2)
    (fun _ _ => contDiffAt_snd)


theorem tail_estimate (hk : IsCompact K) (hp : 0 < R)
    (hu : Cuts l K R F f) (hv : Cuts l K (2*R) F f) :
    Data l (cap K R) 2 (fun i => recover R ∘ inputs R (F i)) (recover R ∘ inputs R f) := by
  have ht : IsCompact (cap K R) := isCompact_Icc.prod hk
  have hs : Data l (cap K R) 2 (fun _ => Prod.fst) Prod.fst :=
    Data.static (fun _ _ => contDiffAt_fst)
  have hc : Data l (cap K R) 2 (fun i => inputs R (F i)) (inputs R f) :=
    hs.both ((hu.raised hk R).both (hv.raised hk R) ht) ht
  exact hc.project ht (fun z hz => recover_smooth R ((compact_mem hp).1.trans_le hz.1.1))

structure EndSection (K : Set X) (r R : ℝ) (f : ℝ × X → Profile) : Prop where
  norm : Band.Normalized K f
  smooth : ∀ z ∈ cap K R, ContDiffAt ℝ 2 f z
  ray : ∀ x ∈ K, (Band.ray f x).Straight r

theorem EndSection.values (h : EndSection K r R f) (hr : r < R) :
    EqOn (recover R ∘ inputs R f) f (interior (cap K R)) := by
  unfold cap
  rw [interior_prod_eq,interior_Icc]
  intro z hz
  have hx := interior_subset hz.2
  exact recover_eq h.norm hr hx (h.ray _ hx) hz.1

theorem tail_data (hk : IsCompact K) (hd : K ⊆ closure (interior K)) (hr : r < R)
    (hp : 0 < R) (hu : Cuts l K R F f) (hv : Cuts l K (2*R) F f)
    (hf : EndSection K r R f) (hF : ∀ᶠ i in l, EndSection K r R (F i)) :
    Data l (cap K R) 2 F f :=
  (tail_estimate hk hp hu hv).transfer (dense_strip (compact_mem hp).2 hd)
    hf.smooth (hF.mono fun _ hi => hi.smooth) (hf.values hr) (hF.mono fun _ hi => hi.values hr)

end Vacuum.Flow.Optical
