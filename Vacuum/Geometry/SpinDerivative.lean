module

public import Vacuum.Geometry.SpinFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
Differentiate the actual frame components of R and then apply the
projection to the five complex components. This supplies all four
connection terms in the measured derivative.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

namespace Lorentz

variable (M : Lorentz) {x : Vec} {B C U V : Vec → Vec}

theorem rm_field (B C U V : Vec → Vec) :
    (fun y => M.rm y (B y) (C y) (U y) (V y)) =
    fun y => -M.pair id (fun z => M.curvatureField B C z (V z)) U y := by
  funext y
  simp [pair,rm,curvatureField,curvatureEnd_apply]

theorem rm_field_diff (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hb : DifferentiableAt ℝ B x) (hc : DifferentiableAt ℝ C x)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (fun y => M.rm y (B y) (C y) (U y) (V y)) x := by
  rw [M.rm_field]
  exact (M.pair_diff (σ := id) hx differentiableAt_id
    ((M.curvatureField_diff hx h₃ hb hc).clm_apply hv) hu).neg

theorem D_rm_field (hx : x ∈ M.domain) (h₃ : ContDiffAt ℝ 3 M.g x)
    (hb : DifferentiableAt ℝ B x) (hc : DifferentiableAt ℝ C x)
    (hu : DifferentiableAt ℝ U x) (hv : DifferentiableAt ℝ V x) (a : Vec) :
    D a (fun y => M.rm y (B y) (C y) (U y) (V y)) x =
      M.g x (M.nablaR x a (B x) (C x) (V x)) (U x) +
      (M.rm x (M.cov id a B x) (C x) (U x) (V x) +
       M.rm x (B x) (M.cov id a C x) (U x) (V x) +
       M.rm x (B x) (C x) (M.cov id a U x) (V x) +
       M.rm x (B x) (C x) (U x) (M.cov id a V x)) := by
  have hF := M.curvatureField_diff hx h₃ hb hc
  have hd := M.D_pair (σ := id) hx differentiableAt_id (hF.clm_apply hv) hu a
  rw [M.rm_field, D, fderiv_fun_neg, neg_apply]
  unfold D at hd
  rw [hd]
  unfold pair
  rw [M.cov_apply hF hv, M.nabla_curvatureField hx h₃ hb hc]
  simp only [slotTerm, curvatureField, curvatureEnd_apply, id_eq, add_apply,
    map_add, map_neg, neg_apply, rm]
  ring

end Lorentz

namespace Spin

variable {M : Lorentz} {E : Tetrad} {x : Vec}

/-- Five actual complex Weyl measurements. -/
def W (M : Lorentz) (E : Tetrad) (x : Vec) : Pack := read (components M E x)

/-- Directional derivative taken in the underlying real chart. -/
def dW (M : Lorentz) (E : Tetrad) (x u : Vec) : Pack := fun h =>
  D u (fun y => W M E y h) x

theorem FrameAt.components_diff (h : FrameAt M E x) (h₃ : ContDiffAt ℝ 3 M.g x)
    (i j k l : Slot) :
    DifferentiableAt ℝ (fun y => components M E y i j k l) x :=
  M.rm_field_diff h.here.inside h₃ (h.diff i) (h.diff j) (h.diff k) (h.diff l)

theorem FrameAt.D_components (h : FrameAt M E x) (h₃ : ContDiffAt ℝ 3 M.g x)
    (u : Vec) (i j k l : Slot) :
    D u (fun y => components M E y i j k l) x =
      (covComponents M E x u + (coeff M E x u).act (components M E x)) i j k l := by
  unfold components
  rw [M.D_rm_field h.here.inside h₃ (h.diff i) (h.diff j) (h.diff k) (h.diff l),
    h.expand_cov u i, h.expand_cov u j, h.expand_cov u k, h.expand_cov u l]
  simp only [Lorentz.rm,M.R_add_left,M.R_add_mid,M.R_add_right,M.R_smul_left,
    M.R_smul_mid,M.R_smul_right,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
    Pi.add_apply,covComponents,Coefficients.act,Fin.sum_univ_four]

theorem mk_diff {f g : Vec → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => (⟨f y,g y⟩:ℂ)) x :=
  Complex.equivRealProdCLM.symm.differentiableAt.comp x (hf.prodMk hg)

theorem D_mk {f g : Vec → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (u : Vec) :
    D u (fun y => (⟨f y,g y⟩:ℂ)) x = (⟨D u f x,D u g x⟩:ℂ) := by
  have e := Complex.equivRealProdCLM.symm.hasFDerivAt.comp x
    (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact DFunLike.congr_fun e.fderiv u

theorem D_div {f : Vec → ℝ} (hf : DifferentiableAt ℝ f x) (u : Vec) (c : ℝ) :
    D u (fun y => f y / c) x = D u f x / c := by
  simp only [div_eq_mul_inv]
  rw [D, fderiv_mul_const hf, smul_apply, smul_eq_mul,mul_comm]
  rfl

theorem div_diff {f : Vec → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    DifferentiableAt ℝ (fun y => f y / c) x := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (differentiableAt_const _)

theorem D_neg_real (f : Vec → ℝ) (u : Vec) : D u (fun y => -f y) x = -D u f x := by
  rw [D, fderiv_fun_neg, neg_apply]
  rfl

theorem FrameAt.W_diff (h : FrameAt M E x) (h₃ : ContDiffAt ℝ 3 M.g x) (i : Fin 5) :
    DifferentiableAt ℝ (fun y => W M E y i) x := by
  have hd := h.components_diff h₃
  fin_cases i <;> simp [W,read,blade] <;> apply mk_diff
  all_goals first | apply hd | apply div_diff; apply hd |
    apply div_diff; exact (hd _ _ _ _).neg | exact (hd _ _ _ _).neg

theorem read_derivative {F : Vec → Tensor}
    (hd : ∀ i j k l, DifferentiableAt ℝ (fun y => F y i j k l) x) (u : Vec) :
    (fun i => D u (fun y => read (F y) i) x) =
      read (fun i j k l => D u (fun y => F y i j k l) x) := by
  have hb (i j : Blade) : DifferentiableAt ℝ (fun y => blade (F y) i j) x := hd _ _ _ _
  have hn (i j : Blade) : DifferentiableAt ℝ (fun y => -blade (F y) i j) x := (hb i j).neg
  funext i
  fin_cases i <;> simp only [read] <;> simp
  · exact D_mk (hb 1 1) (hb 1 2) u
  · rw [D_mk (div_diff (hb 0 1) 2) (div_diff (hb 0 2) 2), D_div (hb 0 1), D_div (hb 0 2)]
    rfl
  · rw [D_mk (div_diff (hb 0 0) 4) (div_diff (hb 0 5) 2), D_div (hb 0 0), D_div (hb 0 5)]
    rfl
  · rw [D_mk (div_diff (hn 0 3) 2) (div_diff (hb 0 4) 2), D_div (hn 0 3), D_div (hb 0 4),
      D_neg_real]
    rfl
  · rw [D_mk (hb 3 3) (hn 3 4), D_neg_real]
    rfl

/-- Measured derivative = projection of ∇R plus all moving-frame terms. -/
theorem FrameAt.dW_eq (h : FrameAt M E x) (hv : M.IsVacuum)
    (h₃ : ContDiffAt ℝ 3 M.g x) (u : Vec) :
    let c := coeff M E x u
    dW M E x u = read (covComponents M E x u) + term c.A c.B c.C (W M E x) := by
  have e : (fun i j k l => D u (fun y => components M E y i j k l) x) =
      covComponents M E x u + (coeff M E x u).act (components M E x) :=
    funext fun i => funext fun j => funext fun k => funext fun l =>
      h.D_components h₃ u i j k l
  unfold dW W
  rw [read_derivative (h.components_diff h₃), e, read_add,
    Coefficients.action _ (h.here.weyl hv)]

end Spin
end Vacuum.Geometry
