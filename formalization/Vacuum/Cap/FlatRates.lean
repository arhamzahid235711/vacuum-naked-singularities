module

public import Vacuum.Cap.RayTerms

/-! Radial integrating factors and the angular commutator.
No normal derivative of a Weyl component is used. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped Topology ComplexConjugate

def rate (k : ℂ) (f : Scalar) (x : Vec) := normal f x - k*rho x*f x

variable {i : Slot} {x : Vec} {f g : Scalar}

theorem rate_angular (hf : ContDiffAt ℝ 2 f x) (hx : Annular x)
    (hi : Horizontal i) (k : ℂ) :
    rate k (D (axis i) f) x = D (axis i) (rate k f) x := by
  have hr := rho_coeff.diff hx.inside
  have hd := hf.differentiableAt (by norm_num)
  have hh : D (axis i) rho x = 0 := by
    rcases hi with rfl|rfl
    · exact radius_angle hx (i:=2) (.inl rfl)
    · exact radius_angle hx (i:=3) (.inr rfl)
  have hm := (differentiableAt_const k).fun_mul hr
  unfold rate normal
  rw [D_sub _ (D_diff _ hf) (hm.fun_mul hd),D_product hm hd,
    D_product (differentiableAt_const k) hr,D_const,hh,D_swap _ _ hf]
  ring

theorem rate_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : ℂ) :
    rate k (f-g) x = rate k f x - rate k g x := by
  have ht : normal (f-g) x = normal f x - normal g x := D_sub _ hf hg
  rw [rate,rate,rate,ht,Pi.sub_apply]
  ring

theorem rate_conj (hf : DifferentiableAt ℝ f x) (k : ℝ) :
    rate k (fun y => conj (f y)) x = conj (rate k f x) := by
  simp [rate,normal,D_cnj hf,rho]

namespace Face

structure Germ (P : Face) (x : Vec) : Prop where
  left : OpticalAt P.M P.E x
  right : OpticalAt P.N P.F x
  vacuum_left : P.M.IsVacuum
  vacuum_right : P.N.IsVacuum
  N_left : P.E 0 x = axis 0
  N_right : P.F 0 x = axis 0

variable {P : Face} {n : ℕ} {ε : ℝ}

theorem Sample.near (h : P.Sample n x ε) : ∀ᶠ y in 𝓝 x, P.Germ y := by
  filter_upwards [h.left.chart.optical.optical_near,h.right.chart.optical.optical_near,
    h.left.chart.fixed,h.right.chart.fixed] with y hy gy ha hb
  exact ⟨hy,gy,h.left.chart.vacuum,h.right.chart.vacuum,ha,hb⟩

theorem Sample.here (h : P.Sample n x ε) : P.Germ x := h.near.self_of_nhds

theorem Sample.entry_two (h : P.Sample n x ε) (j : Entry) :
    ContDiffAt ℝ 2 (P.entry j) x := ((h.left.reserve.entry_regular j).sub (h.right.reserve.entry_regular j)).of_le
    (by norm_num)

end Face
end Vacuum.Cap.Comparison
