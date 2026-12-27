module

public import Vacuum.Global.GapBianchi

/-!
# Curried multilinear curvature and gap fields

These are the given geometric tensors, bundled for product rules and
operator-norm bounds. No regularity beyond C³ for the metrics is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

def asMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec → E) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r • f x) : Vec →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (LinearMap.mk (AddHom.mk f ha) hs : Vec →ₗ[ℝ] E)

theorem asMap_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Vec → E) (ha hs) (x : Vec) : asMap f ha hs x = f x := rfl

def r₂ (M : Lorentz) (x a c : Vec) : Matrix4 :=
  asMap (fun b => M.R x a b c) (fun b b' => M.R_add_mid x a b b' c)
    (fun r b => M.R_smul_mid x a r b c)

def rm₁ (M : Lorentz) (x b c d : Vec) : Covec :=
  (M.g x).flip c |>.comp
    (asMap (fun a => M.R x a b d) (fun a a' => M.R_add_left x a a' b d)
      (fun r a => M.R_smul_left x r a b d))

def rm₂ (M : Lorentz) (x a c d : Vec) : Covec :=
  (M.g x).flip c |>.comp (r₂ M x a d)

def rm₃ (M : Lorentz) (x a b d : Vec) : Covec := M.g x (M.R x a b d)

def rm₄ (M : Lorentz) (x a b c : Vec) : Covec :=
  (M.g x).flip c |>.comp (asMap (M.R x a b) (M.R_add_right x a b) (M.R_smul_right x a b))

theorem rm₁_apply (M : Lorentz) (x b c d a : Vec) :
    rm₁ M x b c d a = M.rm x a b c d := rfl

theorem rm₂_apply (M : Lorentz) (x a c d b : Vec) :
    rm₂ M x a c d b = M.rm x a b c d := rfl

theorem rm₃_apply (M : Lorentz) (x a b d c : Vec) :
    rm₃ M x a b d c = M.rm x a b c d := rfl

theorem rm₄_apply (M : Lorentz) (x a b c d : Vec) :
    rm₄ M x a b c d = M.rm x a b c d := rfl

variable {M N : Lorentz} {x : Vec} {X A B C Z : Vec → Vec}

theorem R_c1 (hx : x ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g x) (a b d : Vec) :
    ContDiffAt ℝ 1 (fun y => M.R y a b d) x := by
  have hΓ := M.Γ_c2 hx hr
  have h (v : Vec) : ContDiffAt ℝ 1 (fun y => M.Γ y v) x :=
    (hΓ.of_le (by norm_num)).clm_apply contDiffAt_const
  have j (v : Vec) : ContDiffAt ℝ 1 (fun y => M.Γ y v d) x :=
    (h v).clm_apply contDiffAt_const
  have k (u v : Vec) : ContDiffAt ℝ 1 (fun y => D u M.Γ y v d) x :=
    ((D_regular u hΓ (m := 1) (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact (((k a b).sub (k b a)).add ((h a).clm_apply (j b))).sub ((h b).clm_apply (j a))

theorem rm_c1 (hx : x ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g x) (a b c d : Vec) :
    ContDiffAt ℝ 1 (fun y => M.rm y a b c d) x :=
  ((hr.of_le (by norm_num)).clm_apply (R_c1 hx hr a b d)).clm_apply contDiffAt_const

theorem c1_slots (hx : X x ∈ M.domain) (hr : ContDiffAt ℝ 3 M.g (X x))
    (hX : ContDiffAt ℝ 1 X x) (hA : ContDiffAt ℝ 1 A x) (hB : ContDiffAt ℝ 1 B x)
    (hC : ContDiffAt ℝ 1 C x) (hZ : ContDiffAt ℝ 1 Z x) :
    ContDiffAt ℝ 1 (fun y => M.rm (X y) (A y) (B y) (C y) (Z y)) x ∧
    ∀ v, D v (fun y => M.rm (X y) (A y) (B y) (C y) (Z y)) x =
      M.g (X x) (M.nablaR (X x) (D v X x) (A x) (B x) (Z x)) (C x) +
      M.rm (X x) (M.cov X v A x) (B x) (C x) (Z x) +
      M.rm (X x) (A x) (M.cov X v B x) (C x) (Z x) +
      M.rm (X x) (A x) (B x) (M.cov X v C x) (Z x) +
      M.rm (X x) (A x) (B x) (C x) (M.cov X v Z x) := by
  have u (b c d : Vec) : ContDiffAt ℝ 1 (fun y => rm₁ M (X y) b c d) x :=
    Lorentz.regular_by_eval fun a => (rm_c1 hx hr a b c d).comp x hX
  have t (c d : Vec) : ContDiffAt ℝ 1 (fun y => rm₂ M (X y) (A y) c d) x :=
    Lorentz.regular_by_eval fun b => (u b c d).clm_apply hA
  have s (d : Vec) : ContDiffAt ℝ 1 (fun y => rm₃ M (X y) (A y) (B y) d) x :=
    Lorentz.regular_by_eval fun c => (t c d).clm_apply hB
  have r : ContDiffAt ℝ 1 (fun y => rm₄ M (X y) (A y) (B y) (C y)) x :=
    Lorentz.regular_by_eval fun d => (s d).clm_apply hC
  refine ⟨r.clm_apply hZ,fun v => ?_⟩
  have slot {L : Vec → Covec} {E : Vec → Vec} (h : ContDiffAt ℝ 1 L x)
      (he : ContDiffAt ℝ 1 E x) :
      D v (fun y => L y (E y)) x = D v (fun y => L y (E x)) x + L x (D v E x) := by
    rw [D_apply_const _ (h.differentiableAt one_ne_zero)]
    exact D_apply _ (h.differentiableAt one_ne_zero) (he.differentiableAt one_ne_zero)
  have d := D_comp v ((rm_c1 hx hr (A x) (B x) (C x) (Z x)).differentiableAt one_ne_zero)
    (hX.differentiableAt one_ne_zero)
  rw [M.D_rm hx hr] at d
  have eq₄ := slot r hZ
  have eq₃ := slot (s (Z x)) hC
  have eq₂ := slot (t (C x) (Z x)) hB
  have eq₁ := slot (u (B x) (C x) (Z x)) hA
  simp only [rm₁_apply,rm₂_apply,rm₃_apply,rm₄_apply,Function.comp_def] at eq₁ eq₂ eq₃ eq₄ d
  rw [eq₄,eq₃,eq₂,eq₁,d]
  simp only [Lorentz.cov,Lorentz.rm,M.R_add_left,M.R_add_mid,M.R_add_right,map_add,add_apply]
  abel

end Vacuum.Global.Restart
