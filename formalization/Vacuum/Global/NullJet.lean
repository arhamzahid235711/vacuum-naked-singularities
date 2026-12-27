module

public import Vacuum.Global.ConeGeometry

/-!
# A Lorentz differential is determined on a null hyperplane

The transverse direction need not be marked separately. The
nondegenerate source form and equality on the tangent hyperplane
determine the full isometry.
-/

@[expose] public section
noncomputable section
namespace Vacuum.Global

theorem Lorentzian.null_jet {g h : Bilinear4} (hg : Lorentzian g)
    {J K : R4 →L[ℝ] R4} (hJ : ∀ u v, g u v = h (J u) (J v))
    (hK : ∀ u v, g u v = h (K u) (K v))
    {L : R4} (hL : g L L = 0) (he : ∀ u, g L u = 0 → J u = K u) : J = K := by
  have hi : Function.Injective K := by
    intro u v h'
    apply sub_eq_zero.mp
    apply hg.nondegenerate
    intro y
    rw [hK,map_sub,h',sub_self,map_zero]
    rfl
  have hs : Function.Surjective K := LinearMap.surjective_of_injective
    (f := K.toLinearMap) hi
  apply ContinuousLinearMap.ext
  intro w
  by_cases hw : g L w = 0
  · exact he w hw
  obtain ⟨z,hz⟩ := hs (J w)
  have h₀ : g z z = g w w := by rw [hK z z,hJ w w,hz]
  have ht (v : R4) (hv : g L v = 0) : g (z-w) v = 0 := by
    rw [map_sub,sub_apply,hK z v,hJ w v,hz,he v hv,sub_self]
  have ho := ht (z-w) ((hg.symm L (z-w)).trans (ht L hL))
  have h₁ : g (z-w) w = 0 := by
    simp only [map_sub,sub_apply,hg.symm w z,h₀] at ho
    rw [map_sub,sub_apply]
    linarith
  have hzw : z-w = 0 := by
    apply hg.nondegenerate
    intro v
    have hd : g L (v - (g L v / g L w) • w) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,sub_self]
    have h' := ht _ hd
    rwa [map_sub,map_smul,smul_eq_mul,h₁,mul_zero,sub_zero] at h'
  rw [← hz,sub_eq_zero.mp hzw]

end Vacuum.Global
