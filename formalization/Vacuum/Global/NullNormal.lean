module

public import Vacuum.Global.CoordinateIsometry

/-!
# The inward null normal of an affine two-cut

The outgoing generator is kept at its given affine scale. Project the
time orientation off the screen and add an outgoing null multiple to
obtain the unique future null normal paired to −2.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Global

/-- Pointwise cut data. The spatial vectors may be chosen afresh at every
point. No trivialization of the tangent bundle of a sphere is used. -/
structure NullScreen (g : Bilinear4) (T : R4) where
  L : R4
  e₁ : R4
  e₂ : R4
  signature : Lorentzian g
  orientation : g T T < 0
  outgoing : FutureNull g T L
  L₁ : g L e₁ = 0
  L₂ : g L e₂ = 0
  g₁ : g e₁ e₁ = 1
  g₂ : g e₂ e₂ = 1
  g₁₂ : g e₁ e₂ = 0

namespace NullScreen
variable {g : Bilinear4} {T : R4} (s : NullScreen g T)

structure Inward (N : R4) : Prop where
  null : FutureNull g T N
  scale : g s.L N = -2
  first : g s.e₁ N = 0
  second : g s.e₂ N = 0

def W : R4 := T - g s.e₁ T • s.e₁ - g s.e₂ T • s.e₂

theorem W₁ : g s.e₁ s.W = 0 := by
  simp [W,s.g₁,s.g₁₂]

theorem W₂ : g s.e₂ s.W = 0 := by
  simp [W,s.g₂,s.signature.symm s.e₂ s.e₁,s.g₁₂]

theorem W₀ : g s.L s.W = g T s.L := by
  rw [s.signature.symm T s.L]
  simp [W,s.L₁,s.L₂]

theorem time_of_normal {v : R4} (h₁ : g s.e₁ v = 0) (h₂ : g s.e₂ v = 0) :
    g s.W v = g T v := by
  simp [W,h₁,h₂]

theorem W_time : g s.W s.W < 0 := by
  rw [s.time_of_normal s.W₁ s.W₂, s.signature.symm T s.W]
  simp [W]
  nlinarith only [s.orientation,sq_nonneg (g s.e₁ T),sq_nonneg (g s.e₂ T)]

def scale := -2 / g T s.L

def U := s.scale • s.W

theorem scale_pos : 0 < s.scale := div_pos_of_neg_of_neg (by norm_num) s.outgoing.2

theorem norm_U : g s.U s.U < 0 := by
  unfold U
  simp only [map_smul,smul_eq_mul]
  change s.scale * (s.scale * g s.W s.W) < 0
  exact mul_neg_of_pos_of_neg s.scale_pos (mul_neg_of_pos_of_neg s.scale_pos s.W_time)

theorem pair_U : g s.L s.U = -2 := by
  rw [U,map_smul,smul_eq_mul,s.W₀]
  exact div_mul_cancel₀ _ s.outgoing.2.ne

def normal := s.U + (g s.U s.U / 4) • s.L

theorem is_normal : s.Inward s.normal := by
  have hnormal (v : R4) (hw : g v s.W = 0) (hl : g s.L v = 0) :
      g v s.normal = 0 := by
    simp [normal,U,hw,s.signature.symm v s.L,hl]
  have h₁ := hnormal s.e₁ s.W₁ s.L₁
  have h₂ := hnormal s.e₂ s.W₂ s.L₂
  have hp : g s.L s.normal = -2 := by
    rw [normal,map_add,map_smul,s.pair_U,s.outgoing.1]
    simp
  have hu : g s.U s.normal = g s.U s.U / 2 := by
    rw [normal,map_add,map_smul,smul_eq_mul,s.signature.symm s.U s.L,s.pair_U]
    ring
  refine ⟨⟨?_,?_⟩,hp,h₁,h₂⟩
  · calc
      g s.normal s.normal = g s.U s.normal + g s.U s.U / 4 * g s.L s.normal := by
        conv_lhs => arg 1; rw [normal,map_add,map_smul]
        rfl
      _ = 0 := by rw [hu,hp]; ring
  rw [← s.time_of_normal h₁ h₂]
  apply neg_of_mul_neg_right _ s.scale_pos.le
  have h : s.scale * g s.W s.normal = g s.U s.normal := by rw [U,map_smul]; rfl
  rw [h,hu]
  exact div_neg_of_neg_of_pos s.norm_U (by norm_num)

def synth (n : R4) : R4 →ₗ[ℝ] R4 where
  toFun x := x 0 • s.L + x 1 • n + x 2 • s.e₁ + x 3 • s.e₂
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' r x := by simp only [Pi.smul_apply,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply]

variable {s} {n : R4}
namespace Inward

theorem components (h : s.Inward n) (x : R4) :
    g s.L (s.synth n x) = -2 * x 1 ∧ g n (s.synth n x) = -2 * x 0 ∧
    g s.e₁ (s.synth n x) = x 2 ∧ g s.e₂ (s.synth n x) = x 3 := by
  simp [synth,h.null.1,s.outgoing.1,h.scale,h.first,h.second,
    s.L₁,s.L₂,s.g₁,s.g₂,s.g₁₂,s.signature.symm n s.L,s.signature.symm n s.e₁,
    s.signature.symm n s.e₂,s.signature.symm s.e₁ s.L,s.signature.symm s.e₂ s.L,
    s.signature.symm s.e₂ s.e₁]; constructor <;> ring

theorem onto (h : s.Inward n) : Function.Surjective (s.synth n) := by
  apply LinearMap.surjective_of_injective
  intro x y he
  obtain ⟨hl,hn,h₁,h₂⟩ := h.components x
  rw [he,(h.components y).1] at hl
  rw [he,(h.components y).2.1] at hn
  rw [he,(h.components y).2.2.1] at h₁
  rw [he,(h.components y).2.2.2] at h₂
  ext i
  fin_cases i
  · change x 0 = y 0
    linarith only [hn]
  · change x 1 = y 1
    linarith only [hl]
  · exact h₁.symm
  · exact h₂.symm

theorem unique {v : R4} (h : s.Inward n) (h' : s.Inward v) : v = n := by
  obtain ⟨x,hx⟩ := h.onto v
  obtain ⟨hl,_,h₁,h₂⟩ := h.components x
  rw [hx,h'.scale] at hl
  rw [hx,h'.first] at h₁
  rw [hx,h'.second] at h₂
  have hv : x 0 • s.L + n = v := by
    simpa [synth,h₁.symm,h₂.symm,show x 1 = 1 by linarith only [hl]] using hx
  have hq := h'.null.1
  rw [← hv] at hq
  simp [h.null.1,h.scale,s.signature.symm n s.L,s.outgoing.1] at hq
  have hz : x 0 = 0 := by linarith
  simpa [hz] using hv.symm

end Inward
end NullScreen
end Vacuum.Global
