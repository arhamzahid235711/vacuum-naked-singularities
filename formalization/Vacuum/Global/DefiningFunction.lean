module

public import Vacuum.Global.ConformalSign
public import Vacuum.Global.SlabExit

/-!
# A past barrier from a smooth null defining function

Use the negative metric gradient Y so that Y is future null on the
initial boundary. Its squared norm is O(m) by projection in a smooth
collar. A future timelike correction of size O(m) suffices. This proof
does not require a normalized angular coordinate system on the cone.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global

theorem Lorentzian.near_causal_pair {g : Bilinear4} {T Y v : R4} {a d : ℝ}
    (h : Lorentzian g) (ht : g T T < 0) (ha : 0 ≤ a) (hd : 0 < d)
    (hy : g T Y ≤ -d) (hq : g Y Y ≤ 2*a*d) (hv : g v v ≤ 0) (ho : g T v < 0) :
    g Y v ≤ a * (-g T v) := by
  have hY (w : R4) : g (Y + a • T) w = g Y w + a * g T w := by
    rw [map_add,map_smul]
    rfl
  have hh : g (Y+a • T) (Y+a • T) ≤ 0 := by
    rw [hY,map_add,map_add,map_smul,map_smul,h.symm Y T]
    simp only [smul_eq_mul]
    linarith only [hq,mul_le_mul_of_nonneg_left hy ha,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) ht.le]
  have hp : g T (Y + a • T) ≤ 0 := by
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonpos (hy.trans (neg_nonpos.mpr hd.le))
      (mul_nonpos_of_nonneg_of_nonpos ha ht.le)
  have he := h.causal_pair ht hh hp hv ho
  rw [hY] at he
  linarith only [he]

namespace CompactRegion
variable (L : CompactRegion)

/-- Local boundary data. The projected point must stay on a null
piece. At a corner this need only hold from inside the compact
region. The projection need not be differentiable. -/
structure NullEdge (x : R4) where
  Y : R4 → R4
  P : R4 → R4
  B : ℝ
  reg_g : ContDiffAt ℝ 1 L.D.g x
  reg_Y : ContDiffAt ℝ 1 Y x
  dual : ∀ᶠ y in 𝓝 x, y ∈ L.K → ∀ v, L.D.g y (Y y) v = -fderiv ℝ L.m y v
  future : L.D.g x (L.D.T x) (Y x) < 0
  nonneg : 0 ≤ B
  onto : Tendsto P (𝓝 x) (𝓝 x)
  close : ∀ᶠ y in 𝓝 x, y ∈ L.K → 0 < L.m y → dist y (P y) ≤ B * L.m y
  null : ∀ᶠ y in 𝓝 x, y ∈ L.K → 0 < L.m y → L.D.g (P y) (Y (P y)) (Y (P y)) = 0

namespace NullEdge
variable {L} {x : R4}

/-- In a graph chart m = u − ψ, take the coordinate vector in the
u direction. This construction also works at the outer compactified
corner provided nullness extends to the rim. -/
def of_graph (hx : x ∈ L.K) (hz : L.m x = 0) (Y : R4 → R4) (e : R4)
    (hg : ContDiffAt ℝ 1 L.D.g x) (hy : ContDiffAt ℝ 1 Y x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ L.K → ∀ v, L.D.g y (Y y) v = -fderiv ℝ L.m y v)
    (hf : L.D.g x (L.D.T x) (Y x) < 0)
    (hn : ∀ᶠ y in 𝓝 x, y ∈ L.K → 0 < L.m y →
      ∀ z, z = y - L.m y • e → L.D.g z (Y z) (Y z) = 0) :
    L.NullEdge x where
  Y := Y
  P := fun y => y - L.m y • e
  B := ‖e‖
  reg_g := hg
  reg_Y := hy
  dual := he
  future := hf
  nonneg := norm_nonneg _
  onto := by
    have hc : ContinuousAt (fun y => y - L.m y • e) x :=
      continuousAt_id.sub ((L.past _ hx).continuousAt.smul continuousAt_const)
    simpa [hz] using hc.tendsto
  close := by
    filter_upwards with y _ hm
    rw [dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm]
  null := by
    filter_upwards [hn] with y h hk hm
    exact h hk hm _ rfl

variable (h : L.NullEdge x)
include h

theorem linear_error :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ y in 𝓝 x, y ∈ L.K → 0 < L.m y →
      L.D.g y (h.Y y) (h.Y y) ≤ b * L.m y := by
  let f := fun y => L.D.g y (h.Y y) (h.Y y)
  have hf : ContDiffAt ℝ 1 f x := (h.reg_g.clm_apply h.reg_Y).clm_apply h.reg_Y
  obtain ⟨K,U,hU,hf'⟩ := hf.exists_lipschitzOnWith
  refine ⟨K*h.B,mul_nonneg K.coe_nonneg h.nonneg,?_⟩
  filter_upwards [hU,h.onto.eventually hU,h.close,h.null] with y hy hp hc hn he hm
  have hz : f (h.P y) = 0 := hn he hm
  have hd := hf'.dist_le_mul y hy (h.P y) hp
  rw [hz,Real.dist_eq,sub_zero] at hd
  exact (le_abs_self _).trans (hd.trans
    ((mul_le_mul_of_nonneg_left (hc he hm) K.coe_nonneg).trans_eq (mul_assoc _ _ _).symm))

end NullEdge
end CompactRegion
end Vacuum.Global
