module

public import Vacuum.Global.PointwiseComparison

/-!
# Signed separation on a uniform normal neighborhood

These lemmas will upgrade a differentiable metric-preserving
homeomorphism. In particular no second derivative at a chart axis
is needed as an input.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry CoordinateData Variation

theorem Lorentzian.reverse_bound {g : Bilinear4} {T u v : R4} {c : ℝ} (hg : Lorentzian g)
    (hT : g T T < 0) (hu : FutureTimelike g T u) (hv : FutureTimelike g T v)
    (hs : g v v = -c^2) : c*√(-g u u) ≤ -g u v := by
  apply le_of_sq_le_sq _ (neg_nonneg.mpr (hg.timelike_pair hT hu hv).le)
  rw [mul_pow,Real.sq_sqrt (neg_nonneg.mpr hu.1.le),neg_sq,
    show c^2 = -g v v from neg_eq_iff_eq_neg.mp hs.symm,neg_mul_neg]
  obtain ⟨A,k,hk,ht,hA⟩ := hg.adapt hu.1
  obtain ⟨x,rfl⟩ := A.surjective v
  rw [← ht,hA,hA,hA,mink_time_left,mink_time_left]
  have h₀ : timeAxis 0 = 1 := rfl
  rw [h₀]
  unfold mink
  linarith only [sq_nonneg (k*x 1),sq_nonneg (k*x 2),sq_nonneg (k*x 3)]

structure Normal (M : Lorentz) (T : Vec → Vec) (p : Vec) where
  G : (orientedData M T).Fan p
  oriented : Oriented M T
  W : Set Vec
  openW : IsOpen W
  center : p ∈ W
  inside : W ⊆ M.domain
  ready : ∀ x ∈ W, G.Ready x
  tube : ∀ x ∈ W, ∀ y ∈ W, G.Tube M y x

namespace Normal

variable {M : Lorentz} {T : Vec → Vec} {p x y q : Vec}

theorem exists_of_fan (G : (orientedData M T).Fan p) (ho : Oriented M T)
    (hp : p ∈ M.domain) : Nonempty (Normal M T p) := by
  obtain ⟨U,hU,V,hV,ht⟩ := mem_nhds_prod_iff.mp (G.tube_near hp)
  obtain ⟨W,h,hw,hp'⟩ := mem_nhds_iff.mp (inter_mem (M.isOpen.mem_nhds hp)
    (inter_mem G.ready_near (inter_mem hU hV)))
  exact ⟨⟨G,ho,W,hw,hp',fun _ hx => (h hx).1,fun _ hx => (h hx).2.1,
    fun x hx y hy => ht (show (x,y) ∈ U ×ˢ V from ⟨(h hx).2.2.1,(h hy).2.2.2⟩)⟩⟩

variable (A : Normal M T p)

def Timelike (x y : Vec) := FutureTimelike (M.g x) (T x) (A.G.aim y x)
def S (x y : Vec) := separation M (A.G.aim y) x
def L (x y : Vec) := branch M T (A.G.aim y) x

theorem around : A.W ∈ 𝓝 p := A.openW.mem_nhds A.center

theorem tubes (hx : x ∈ A.W) (hy : y ∈ A.W) :
    ∀ᶠ z in 𝓝 x, A.G.Tube M y z :=
  (A.openW.eventually_mem hx).mono fun _ h => A.tube _ h _ hy

theorem fixed (hx : x ∈ A.W) (hy : y ∈ A.W) :
    Fixed M (A.G.points y) (A.G.velocities y) (A.G.aim y) y x :=
  Fan.fixed (fun _ _ => rfl) (A.tubes hx hy)

theorem derivative (hx : x ∈ A.W) (hy : y ∈ A.W) :
    HasFDerivAt (fun z => A.S z y) (M.g x ((2:ℝ) • A.G.aim y x)) x := by
  have hv := (A.tube _ hx _ hy).aim_c3.differentiableAt (by norm_num)
  have hd := ((((M.g_diff (A.inside hx)).clm_apply hv).clm_apply hv).neg).hasFDerivAt
  convert hd using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  exact (Fan.first (fun _ _ => rfl) (A.tubes hx hy) v).symm

theorem level_cont (hx : x ∈ A.W) (hy : y ∈ A.W) :
    ContinuousAt (fun z => A.L z y) x :=
  branch_cont A.oriented (A.inside hx) (A.tube _ hx _ hy).aim_c3.continuousAt

theorem level_deriv (hx : x ∈ A.W) (hy : y ∈ A.W) (h : 0 < A.L x y) :
    HasFDerivAt (fun z => A.L z y) (M.g x ((2:ℝ) • A.G.aim y x)) x :=
  (A.derivative hx hy).congr_of_eventuallyEq
    (branch_germ A.oriented (A.inside hx) (A.tube _ hx _ hy).aim_c3.continuousAt h)

theorem level_eq (hx : x ∈ A.W) (hy : y ∈ A.W) (h : 0 < A.L x y) :
    A.L x y = A.S x y :=
  (branch_germ A.oriented (A.inside hx) (A.tube _ hx _ hy).aim_c3.continuousAt h).self_of_nhds

theorem target_cont (hx : x ∈ A.W) (hy : y ∈ A.W) : ContinuousAt (A.S x) y := by
  have h : ContinuousAt (fun q => A.G.aim q x) y :=
    (A.tube _ hx _ hy).smooth.continuousAt.comp (f := fun q => (x,q))
      (continuousAt_const.prodMk continuousAt_id)
  exact (((M.g x).continuous.continuousAt.comp h).clm_apply h).neg

theorem timelike_open (hx : x ∈ A.W) (hy : y ∈ A.W) (h : A.Timelike x y) :
    ∀ᶠ z : Phase in 𝓝 (x,y), A.Timelike z.1 z.2 := by
  have hv := (A.tube _ hx _ hy).smooth.continuousAt
  have hg := (M.g_diff (A.inside hx)).continuousAt.comp
    (f := Prod.fst) (x := (x,y)) continuousAt_fst
  have ht := (A.oriented.cont.continuousAt (M.isOpen.mem_nhds (A.inside hx))).comp
    (f := Prod.fst) (x := (x,y)) continuousAt_fst
  exact (((hg.clm_apply hv).clm_apply hv).eventually (eventually_lt_nhds h.1)).and
    (((hg.clm_apply ht).clm_apply hv).eventually (eventually_lt_nhds h.2))

end Normal
end Vacuum.Global
