module

public import Vacuum.Cap.ShearMass
public import Vacuum.Geometry.RoundCollar

/-! The physical two-cut estimates use one atlas transition in each
approximation. The reverse estimate follows from reciprocity, including
the spin phase in the overlap. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set
open scoped Topology ComplexConjugate

theorem reciprocal {x : Vec} (hx : angles x ∈ punctured) :
    changePhase x * changePhase (changeChart x) = 1 := by
  have hp := complexCoord_nonzero hx
  have hc : conj (complexCoord (angles x)) ≠ 0 := by simpa using hp
  rw [changePhase,changePhase,change_angles,unit,unit,invert_complex hx,map_inv₀]
  field_simp

theorem reverse_pair {A B : System} {u v : ℝ} {n : ℕ} (h : Pair A B n u v) :
    Pair B A n u v := by
  have hr (z : Point) (hz : z ∈ punctured) :
      ∀ᶠ x in 𝓝 (place u v z),
        A.shear (changeChart x) = changePhase x ^ 2 * B.shear x ∧
        A.scalar (changeChart x) = B.scalar x := by
    have ha : angles (place u v z) ∈ punctured := by rwa [angle_place]
    have hd : Tendsto changeChart (𝓝 (place u v z)) (𝓝 (place u v (invert z))) := by
      rw [← Round.transition]
      exact (chart_smooth ha 1).continuousAt
    filter_upwards [angles.continuous.continuousAt.eventually (punctured_open.eventually_mem ha),
      hd.eventually (h.shear _ (invert_mem hz)),hd.eventually (h.scalar _ (invert_mem hz))]
      with x hx hs ht
    rw [chart_reverse hx] at hs ht
    rw [hs,← mul_assoc,← mul_pow,reciprocal hx,one_pow,one_mul]
    exact ⟨rfl,ht.symm⟩
  exact ⟨h.second,h.first,fun z hz => (hr z hz).mono fun _ hx => hx.1,
    fun z hz => (hr z hz).mono fun _ hx => hx.2⟩

def both (u v : ℝ) (f g : Vec → ℝ) :=
  Round.slice u v f + Round.slice u v g

def square (f : Scalar) (x : Vec) := normSq (f x)

def full (f : Scalar) (x : Vec) := angular f x + square f x

theorem base_sq (f : Scalar) : sumSq 0 f = square f := by
  funext x
  simp [sumSq,bundle,iter,square]

theorem base_angular (f : Scalar) : angularSum 0 f = angular f := by
  funext x
  rw [angularSum,base_sq,base_sq]
  rfl

theorem base_full (f : Scalar) : shearAndAngle 0 f = full f := by
  funext x
  rw [shearAndAngle,base_angular,base_sq]
  rfl

private theorem high_zero (f : Scalar) : highSum 0 0 f = angular f := by
  funext x
  simp only [highSum,ite_true,add_zero,base_angular]

private theorem high_two (f : Scalar) : highSum 2 0 f = full f := by
  funext x
  norm_num [highSum,base_angular,base_sq,full]

private theorem exchange (p : Bool) (A B : System) (u v : ℝ) :
    bill p 0 B A u v = bill p 0 A B u v := by unfold bill; ring

theorem paired_incoming {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B u v, onTile K u v → Pair A B 0 u v →
      both u v (full A.shear) (full B.shear) ≤ C *
        (both u v (angular A.scalar) (angular B.scalar) +
          both u v (square A.rhs) (square B.rhs)) := by
  obtain ⟨C,hC,hb⟩ := incoming_both hc hk
  refine ⟨2*C,by positivity,fun A B u v ht h => ?_⟩
  have h₁ := hb A B u v ht h
  have h₂ := hb B A u v ht (reverse_pair h)
  rw [exchange true A B] at h₂
  have hh := add_le_add h₁ h₂
  rw [← two_mul,← mul_assoc] at hh
  simpa only [bill,base_full,high_zero,spin,target,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true,add_zero,base_angular,base_sq,both,add_assoc] using hh

theorem paired_outgoing {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B u v, onTile K u v → Pair A B 0 u v →
      both u v (angular A.scalar) (angular B.scalar) ≤ C *
        (both u v (full A.shear) (full B.shear) +
          both u v (square A.rhs) (square B.rhs)) := by
  obtain ⟨C,hC,hb⟩ := conormal_comparison false 0 hc hk
  refine ⟨2*C,by positivity,fun A B u v ht h => ?_⟩
  have h₁ := hb A B u v ht h
  have h₂ := hb B A u v ht (reverse_pair h)
  rw [exchange false A B] at h₂
  have hh := add_le_add h₁ h₂
  rw [← two_mul,← mul_assoc] at hh
  simpa only [bill,high_two,spin,target,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true,base_angular,base_sq,both,add_assoc] using hh

end Vacuum.Cap.Comparison
