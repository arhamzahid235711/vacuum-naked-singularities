module

public import Vacuum.Analysis.Angular
public import Vacuum.Analysis.Residual

/-!
# From the uncommuted transport PDE to its jet equation

The coordinate vector X may include a constant time component. Thus
the same statement applies to mixed time and space derivatives. The
two error terms require strictly lower derivatives of the unknown.
-/

@[expose] public section
noncomputable section
open Filter Set Topology

namespace Vacuum.Commutator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Row (n : ℕ) (X : E → E) (c G Y : E → ℂ) (x : E) : Prop where
  velocity : ContDiffAt ℝ n X x
  coefficient : ContDiffAt ℝ n c x
  source : ContDiffAt ℝ n G x
  field : ContDiffAt ℝ (n+1 : ℕ) Y x
  equation : ∀ᶠ y in 𝓝 x, fderiv ℝ Y y (X y) = c y * Y y + G y

def forcing (X : E → E) (c G Y : E → ℂ) (x : E) :=
  (G + (fun y => (c y - c x) * Y y)) - along (remainder X x) Y

variable {n : ℕ} {X : E → E} {c G Y : E → ℂ} {x : E} {C M : ℝ}

theorem Row.forcing_smooth (h : Row n X c G Y x) :
    ContDiffAt ℝ n (forcing X c G Y x) x := by
  have hY := h.field.of_le (show (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
  have hD : ContDiffAt ℝ n (fderiv ℝ Y) x := h.field.fderiv_right (by simp)
  have hr : ContDiffAt ℝ n (remainder X x) x :=
    h.velocity.sub (linearPart_smooth ..).contDiffAt
  exact (h.source.add ((h.coefficient.sub contDiffAt_const).mul hY)).sub (hD.clm_apply hr)

theorem Row.commute (h : Row n X c G Y x) (m : Fin n → E) :
    fderiv ℝ (iteratedFDeriv ℝ n Y) x (X x) m =
      c x * iteratedFDeriv ℝ n Y x m + iteratedFDeriv ℝ n (forcing X c G Y x) x m -
      ∑ i, iteratedFDeriv ℝ n Y x (Function.update m i (fderiv ℝ X x (m i))) := by
  have hg : along (linearPart x (X x) (fderiv ℝ X x)) Y =ᶠ[𝓝 x]
      (c x • Y + forcing X c G Y x) := by
    filter_upwards [h.equation] with y hy
    simp only [forcing,along,remainder,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      map_sub,hy]
    ring
  have hY : ContDiffAt ℝ n Y x := h.field.of_le (by exact_mod_cast Nat.le_succ _)
  have he := (hg.iteratedFDeriv ℝ n).self_of_nhds
  rw [iteratedFDeriv_add_apply (show ContDiffAt ℝ n (c x • Y) x from
    (contDiffAt_const (c := c x)).smul hY) h.forcing_smooth,
      iteratedFDeriv_const_smul_apply hY] at he
  have hh := affine x (X x) (fderiv ℝ X x) h.field m
  rw [he,show linearPart x (X x) (fderiv ℝ X x) x = X x by simp [linearPart]] at hh
  exact eq_sub_of_add_eq hh.symm

def sourceBound (n : ℕ) (C M : ℝ) := C + 2^(n+1) * C * M

theorem sourceBound_nonneg (n : ℕ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    0 ≤ sourceBound n C M := by unfold sourceBound; positivity

theorem Row.forcing_bound (h : Row n X c G Y x) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hX : Bounds n X x C) (hc : Bounds n c x C) (hG : ‖iteratedFDeriv ℝ n G x‖ ≤ C)
    (hY : ∀ i < n, ‖iteratedFDeriv ℝ i Y x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (forcing X c G Y x) x‖ ≤ sourceBound n C M := by
  have hd : ContDiffAt ℝ n Y x := h.field.of_le (by exact_mod_cast Nat.le_succ _)
  have hv : ContDiffAt ℝ n (along (remainder X x) Y) x :=
    (h.field.fderiv_right (by simp)).clm_apply (h.velocity.sub (linearPart_smooth ..).contDiffAt)
  have hr := (h.coefficient.sub (contDiffAt_const (c := c x))).mul hd
  rw [forcing,iteratedFDeriv_sub_apply (show ContDiffAt ℝ n
    (G + (fun y => (c y - c x) * Y y)) x from h.source.add hr) hv,
    iteratedFDeriv_add_apply h.source hr]
  have h₁ := coefficient_residual h.coefficient hd hC hM hc hY
  have h₂ := velocity_residual h.velocity h.field hC hM hX hY
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add hG h₁)) h₂).trans_eq
  unfold sourceBound
  ring

variable {a b δ : ℝ} {Z : ℝ → E}

theorem jet_equation (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hz : ∀ t ∈ Icc a b, HasDerivAt Z (X (Z t)) t)
    (hr : ∀ t ∈ Icc a b, Row n X c G Y (Z t))
    (hs : ∀ t ∈ Icc a b, (c (Z t)).re ≤ -δ)
    (hX : ∀ t ∈ Icc a b, Bounds n X (Z t) C)
    (hc : ∀ t ∈ Icc a b, Bounds n c (Z t) C)
    (hG : ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ n G (Z t)‖ ≤ C)
    (hY : ∀ t ∈ Icc a b, ∀ i < n, ‖iteratedFDeriv ℝ i Y (Z t)‖ ≤ M) :
    Angular.Equation (iteratedFDeriv ℝ n Y ∘ Z)
      (fun t => fderiv ℝ X (Z t)) a b δ (sourceBound n C M) := by
  intro t ht
  have h := hr t ht
  have hd := h.field.differentiableAt_iteratedFDeriv (m := n)
    (by exact_mod_cast Nat.lt_succ_self _)
  exact ⟨_,_,_,hs t ht,h.forcing_bound hC hM (hX t ht) (hc t ht) (hG t ht) (hY t ht),
    hd.hasFDerivAt.comp_hasDerivAt t (hz t ht),h.commute⟩

end Vacuum.Commutator
