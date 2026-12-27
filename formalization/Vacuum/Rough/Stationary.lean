module

public import Vacuum.Rough.Frozen
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiating the terminal shear equation

In logarithmic time t = log(a₀/z), the initial datum at t = 0 is
zero. The stationary, possibly rotating first order operator commutes
with ∂t. The resulting initial datum for M = -∂t H is the forcing.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Vacuum.Rough.Polar

abbrev Band := ℝ × Point
def e₀ : Band := (1,0,0)
def e₁ : Band := (0,1,0)
def e₂ : Band := (0,0,1)

private theorem pair {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A} {g : ℝ → B}
    {u : A} {v : B} {s : ℝ} (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) :
    HasDerivAt (fun x => (f x,g x)) (u,v) s := by
  simpa using (hf.hasFDerivAt.prodMk hg.hasFDerivAt).hasDerivAt

theorem t_path (p : Point) (s : ℝ) : HasDerivAt (fun t => (t,p)) e₀ s :=
  pair (hasDerivAt_id' _) (hasDerivAt_const _ p)

theorem x_path (t : ℝ) (p : Point) : HasDerivAt (fun x => (t,x,p.2)) e₁ p.1 :=
  pair (hasDerivAt_const _ _) (pair (hasDerivAt_id' _) (hasDerivAt_const _ _))

theorem y_path (t : ℝ) (p : Point) : HasDerivAt (fun y => (t,p.1,y)) e₂ p.2 :=
  pair (hasDerivAt_const _ _) (pair (hasDerivAt_const _ _) (hasDerivAt_id' _))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {a : Area} {B : Drift a} {κ : ℝ}

def part (H : Band → W) (v : Band) (q : Band) := fderiv ℝ H q v

theorem part_reg {H : Band → W} {q : Band} (h : ContDiffAt ℝ 2 H q) (v : Band) :
    ContDiffAt ℝ 1 (part H v) q :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem part_symm {H : Band → W} {q : Band} (h : ContDiffAt ℝ 2 H q) (u v : Band) :
    part (part H u) v q = part (part H v) u q := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he (w z : Band) : part (part H w) z q = fderiv ℝ (fderiv ℝ H) q z w := by
    unfold part
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const w q)).fderiv]
    simp
  rw [he,he]
  exact h.isSymmSndFDerivAt (by simp) v u

/-- C² germs through the polar edges and the terminal face. The
equation is required only on the physical half cylinder. -/
structure Terminal (B : Drift a) (κ : ℝ) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] where
  H : Band → W
  F : Point → W
  R : Point → W →L[ℝ] W
  reg : ∀ t, 0 ≤ t → ∀ p ∈ box, ContDiffAt ℝ 2 H (t,p)
  zero : ∀ p ∈ box, H (0,p) = 0
  seam : ∀ t, 0 ≤ t → ∀ x ∈ Ioo 0 Real.pi, H (t,x,2*Real.pi) = H (t,x,0)
  skew : ∀ p ∈ inside, ∀ v, inner ℝ v (R p v) = 0
  equation : ∀ t, 0 ≤ t → ∀ p ∈ inside,
    part H e₀ (t,p) = B.X p • part H e₁ (t,p) + B.Y p • part H e₂ (t,p) +
      R p (H (t,p)) + (B.D p/2-2*κ) • H (t,p) - F p

namespace Terminal
variable (T : Terminal B κ W)

def M (t : ℝ) (p : Point) := -part T.H e₀ (t,p)
def variation (v : Band) (t : ℝ) (p : Point) := -part (part T.H e₀) v (t,p)

theorem init {p : Point} (hp : p ∈ inside) : T.M 0 p = T.F p := by
  have hd := ((T.reg 0 le_rfl p (contained hp)).differentiableAt (by decide)).hasFDerivAt
  have hx : part T.H e₁ (0,p) = 0 := by
    have eq : (fun x => T.H (0,x,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with x hx
      exact T.zero (x,p.2) (contained ⟨hx,hp.2⟩)
    exact (hd.comp_hasDerivAt p.1 (x_path 0 p)).unique
      ((hasDerivAt_const _ (0:W)).congr_of_eventuallyEq eq)
  have hy : part T.H e₂ (0,p) = 0 := by
    have eq : (fun y => T.H (0,p.1,y)) =ᶠ[𝓝 p.2] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with y hy
      exact T.zero (p.1,y) (contained ⟨hp.1,hy⟩)
    exact (hd.comp_hasDerivAt p.2 (y_path 0 p)).unique
      ((hasDerivAt_const _ (0:W)).congr_of_eventuallyEq eq)
  simp [M,T.equation 0 le_rfl p hp,hx,hy,T.zero p (contained hp)]

theorem periodic {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Ioo 0 Real.pi) :
    T.M t (x,2*Real.pi) = T.M t (x,0) := by
  have hp : (x,2*Real.pi) ∈ box :=
    ⟨Ioo_subset_Icc_self hx,right_mem_Icc.mpr (by positivity)⟩
  have hq : (x,0) ∈ box := ⟨Ioo_subset_Icc_self hx,left_mem_Icc.mpr (by positivity)⟩
  have h (p : Point) (h : p ∈ box) : HasDerivWithinAt (fun s => T.H (s,p))
      (part T.H e₀ (t,p)) (Ici t) t :=
    (((T.reg t ht p h).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
      (t_path p t)).hasDerivWithinAt
  apply congrArg Neg.neg
  exact UniqueDiffWithinAt.eq_deriv (Ici t) (uniqueDiffWithinAt_Ici t) (h _ hp) ((h _ hq).congr
     (fun _ hs => T.seam _ (ht.trans hs) x hx) (T.seam _ ht x hx))

theorem evolution {t : ℝ} (ht : 0 < t) {p : Point} (hp : p ∈ inside) :
    HasDerivAt (fun s => T.M s p)
      (B.X p • T.variation e₁ t p + B.Y p • T.variation e₂ t p +
        T.R p (T.M t p) + (B.D p/2-2*κ) • T.M t p) t := by
  have hr := T.reg _ ht.le _ (contained hp)
  have hd : HasDerivAt (fun s => T.H (s,p)) (part T.H e₀ (t,p)) t :=
    (hr.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (t_path p t)
  have hu (v : Band) : HasDerivAt (fun s => part T.H v (s,p))
      (part (part T.H e₀) v (t,p)) t := by
    rw [part_symm hr]
    exact ((part_reg hr v).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      (t_path p t)
  have hh := (((((hu e₁).const_smul (B.X p)).add ((hu e₂).const_smul (B.Y p))).add
      ((T.R p).hasFDerivAt.comp_hasDerivAt t hd)).add
      (hd.const_smul (B.D p/2-2*κ))).sub_const (T.F p)
  have hm : HasDerivAt (fun s => part T.H e₀ (s,p)) _ t :=
    hh.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => T.equation _ hs.le p hp)
  convert hm.neg using 1
  · rfl
  simp only [variation,M,smul_neg,map_neg,neg_add]

theorem M_cont {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (T.M t) box := by
  intro p hp
  exact (part_reg (T.reg t ht p hp) e₀).continuousAt.neg.comp_continuousWithinAt
    (show Continuous (fun x : Point => (t,x)) by fun_prop).continuousAt.continuousWithinAt

def frozen : Frozen B κ W where
  M := T.M
  X := T.variation e₁
  Y := T.variation e₂
  R := fun t p => T.R p (T.M t p)
  mc := fun b _ q hq => (part_reg (T.reg q.1 hq.1.1 q.2 hq.2) e₀).continuousAt.neg.continuousWithinAt
  xc := fun b _ q hq =>
    (((part_reg (T.reg q.1 hq.1.1 q.2 hq.2) e₀).fderiv_right (m:=0) (by norm_num)).clm_apply
      (contDiffAt_const (c:=e₁))).continuousAt.neg.continuousWithinAt
  yc := fun b _ q hq =>
    (((part_reg (T.reg q.1 hq.1.1 q.2 hq.2) e₀).fderiv_right (m:=0) (by norm_num)).clm_apply
      (contDiffAt_const (c:=e₂))).continuousAt.neg.continuousWithinAt
  seam := fun _ ht _ hx => congrArg norm (T.periodic ht hx)
  skew := fun _ _ p hp => T.skew p hp _
  dx := fun t ht p hp =>
    (((part_reg (T.reg t ht.le p (contained hp)) e₀).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (x_path t p)).neg
  dy := fun t ht p hp =>
    (((part_reg (T.reg t ht.le p (contained hp)) e₀).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (y_path t p)).neg
  eqn := fun _ ht _ hp => T.evolution ht hp

end Terminal
end Vacuum.Rough.Polar
