module

public import Vacuum.Global.GaussVariation

/-!
# Differential of signed separation at the moving initial endpoint

The geodesic endpoint q is held fixed. All variations of the initial
point have zero endpoint variation. The first variation therefore
identifies the full metric gradient of the signed squared separation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Variation
open Geometry

variable {M : Lorentz} {σ K : Param → Vec} {v : Vec → Vec} {x q : Vec} {t : ℝ}

def separation (M : Lorentz) (v : Vec → Vec) (x : Vec) : ℝ := -M.g x (v x) (v x)

structure Fixed (M : Lorentz) (σ K : Param → Vec) (v : Vec → Vec) (q x : Vec) : Prop where
  start : σ (0,x) = x
  initial : K (0,x) = v x
  finish : σ (1,x) = q
  along : ∀ t ∈ Icc (0:ℝ) 1, At M σ K (t,x)

theorem Fixed.constant (h : Fixed M σ K v q x) (ht : t ∈ Icc (0:ℝ) 1) :
    speed M σ K (t,x) = -separation M v x := by
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (speed M σ K ∘ atPoint x) 0 s := by
    have he := time_derivative (h.along s hs).speed_diff
    rwa [(h.along s hs).speed_constant] at he
  have he := constant_of_derivative_zero isPreconnected_Icc
    (fun s hs => (hd s hs).hasDerivWithinAt) ht (left_mem_Icc.mpr zero_le_one)
  simpa [atPoint,speed,Lorentz.pair,h.start,h.initial,separation] using he

theorem speed_variation (h : ∀ᶠ y in 𝓝 x, Fixed M σ K v q y)
    (ht : t ∈ Icc (0:ℝ) 1) (w : Vec) :
    D (spatial w) (speed M σ K) (t,x) = -D w (separation M v) x := by
  have he : speed M σ K ∘ atTime t =ᶠ[𝓝 x] fun y => -separation M v y :=
    h.mono fun _ hy => hy.constant ht
  rw [← spatial_derivative (h.self_of_nhds.along t ht).speed_diff,D_congr he]
  simp only [D,fderiv_fun_neg,neg_apply]

theorem first_variation (h : ∀ᶠ y in 𝓝 x, Fixed M σ K v q y) (w : Vec) :
    D w (separation M v) x = M.g x ((2:ℝ) • v x) w := by
  let c := -D w (separation M v) x / 2
  let g (t : ℝ) := mixed M σ K w (t,x) - t*c
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt g 0 s := by
    have hs' := h.self_of_nhds.along s hs
    have he := time_derivative (hs'.mixed_diff w)
    rw [hs'.mixed_time,speed_variation h hs] at he
    have h₁ := he.sub ((hasDerivAt_id' s).mul_const c)
    rw [one_mul,show -D w (separation M v) x / 2 = c from rfl,sub_self] at h₁
    exact h₁
  have h₀ : σ ∘ atTime 0 =ᶠ[𝓝 x] id := h.mono fun _ hy => hy.start
  have h₁ : σ ∘ atTime 1 =ᶠ[𝓝 x] fun _ => q := h.mono fun _ hy => hy.finish
  have ha : D (spatial w) σ (0,x) = w := by
    rw [← spatial_derivative (h.self_of_nhds.along _ (by simp)).diff,D_congr h₀,D_id]
  have hb : D (spatial w) σ (1,x) = 0 := by
    rw [← spatial_derivative (h.self_of_nhds.along _ (by simp)).diff,D_congr h₁,D_const]
  have he := constant_of_derivative_zero isPreconnected_Icc
    (fun s hs => (hd s hs).hasDerivWithinAt) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simp only [g,c,mixed,Lorentz.pair,ha,hb,h.self_of_nhds.start,h.self_of_nhds.initial,
    map_zero,zero_mul,one_mul] at he
  rw [map_smul,smul_apply,smul_eq_mul]
  linarith only [he]

end Vacuum.Global.Variation
