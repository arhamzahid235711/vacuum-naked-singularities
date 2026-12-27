module

public import Vacuum.Fixed.EdgeCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The normalized emitted vector at the moving endpoint

The derivative at fixed affine parameter and the derivative of
the actual endpoint are different. The extra term is a multiple
of the null velocity. The marked old-label variation need not
vanish in the proof.
-/

@[expose] public section
noncomputable section
open Real
namespace Vacuum.Fixed.Meridian.Edge

structure Endpoint (b : Site) (v a : Vec) : Prop where
  null : b.g v v = 0
  first : b.g v b.tangent = 0
  second : b.g v b.F = 0
  variation : ∃ s u w : ℝ, a+s • v =
    -(exp b.d) • b.radial + u • b.tangent + w • b.F

variable {b : Site} {v a : Vec}

theorem Endpoint.pair (h : Endpoint b v a) (ha : b.g v a = 2) :
    b.g v b.incoming = -2 := by
  obtain ⟨s,u,w,he⟩ := h.variation
  have h₁ := congrArg (b.g v) he
  have h₂ := congrArg (b.g v) b.generator
  simp only [map_add,map_sub,map_smul,smul_eq_mul,h.null,h.first,h.second,ha] at h₁ h₂
  linarith

theorem Endpoint.normal (h : Endpoint b v a) (ha : b.g v a = 2) :
    v = b.normal := by
  have hg : b.g b.G (b.j • v) = -2 := by
    rw [map_smul,smul_eq_mul,b.sym]
    have hu := h.pair ha
    rwa [Site.incoming,map_smul,smul_eq_mul] at hu
  have he : b.g (b.W b.z) (b.j • v) = 0 := by
    have hu := h.first
    rw [b.tangent_eq,map_add,map_smul,map_smul,h.second] at hu
    simp only [smul_eq_mul,mul_zero,add_zero] at hu
    rw [map_smul,b.sym,mul_left_cancel₀ b.posh.ne' (hu.trans (mul_zero _).symm),smul_zero]
  have hf : b.g b.F (b.j • v) = 0 := by rw [map_smul,b.sym,h.second,smul_zero]
  have hn : b.g (b.j • v) (b.j • v) = 0 := by simp [h.null]
  have hu : b.j • v = b.outgoing b.z := (b.shifted b.z).unique hg he hf hn
  rw [Site.normal,← hu,inv_smul_smul₀ b.posj.ne']

theorem Site.normal_properties (b : Site) :
    b.g b.normal b.incoming = -2 ∧ b.g b.normal b.normal = 0 ∧
    b.g b.normal b.tangent = 0 ∧ b.g b.normal b.F = 0 := by
  have hu : b.g (b.outgoing b.z) (b.W b.z) = 0 := (b.shifted b.z).gLE
  rw [Site.normal,Site.incoming,b.tangent_eq]
  simp [hu,b.outgoing_G,b.outgoing_null,b.outgoing_F,b.posj.ne']

end Vacuum.Fixed.Meridian.Edge
