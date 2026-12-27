module

public import Vacuum.Global.GapTransport
public import Vacuum.Global.AdapterCurvature

/-!
# Cancellation of the differentiated curvature in a moving frame

The time index is 0 and has negative norm. Contraction of the first pair
uses the actual vacuum divergence and pair symmetry of the differentiated
curvature. The two frames at different points need only be related by an
isometry, with no derivative restrictions here.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

def Frame (M : Lorentz) (x : Vec) (F : Matrix4) : Prop :=
  ∀ u v, M.g x (F u) (F v) = minkowski u v

variable {M N : Lorentz} {Φ : Vec → Vec} {J : Vec → Matrix4} {U x : Vec} {F : Matrix4}

theorem Frame.invertible (h : Frame M x F) : F.IsInvertible := by
  have hi : Function.Injective F := by
    intro u v he
    have hm : minkowski u = minkowski v := by
      ext w
      rw [← h,← h,he]
    simpa only [minkowski_left] using congrArg minkowskiSharp hm
  have hs := LinearMap.surjective_of_injective (f := F.toLinearMap) hi
  exact ⟨(LinearEquiv.ofBijective F.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem Frame.coeff (h : Frame M x F) (u : Vec) (i : Fin 4) :
    sign i * M.g x (F u) (F (axis i)) = u i := by
  rw [h,minkowski_axis,← mul_assoc,sign_mul_sign,one_mul]

theorem Frame.expand (h : Frame M x F) (v : Vec) :
    ∑ i, (sign i * M.g x v (F (axis i))) • F (axis i) = v := by
  obtain ⟨E,he⟩ := h.invertible
  have hs : Function.Surjective F := he ▸ E.surjective
  obtain ⟨u,rfl⟩ := hs v
  simp_rw [h.coeff]
  simpa only [map_sum,map_smul] using congrArg F (vec_expand u)

theorem Frame.trace (h : Frame M x F) (A : Vec →ₗ[ℝ] Vec) :
    ∑ i, sign i * M.g x (A (F (axis i))) (F (axis i)) = ∑ i, A (axis i) i := by
  obtain ⟨E,he⟩ := h.invertible
  let B := E.symm.toLinearEquiv.toLinearMap.comp (A.comp F.toLinearMap)
  have r (u : Vec) : A (F u) = F (B u) := by
    change A (F u) = F (E.symm (A (F u)))
    rw [← he]
    exact (E.apply_symm_apply _).symm
  rw [diagonal_equiv (A := B) h.invertible r]
  exact Finset.sum_congr rfl fun i _ => by rw [r, h.coeff]

def drEnd (M : Lorentz) (x b c d : Vec) : Vec →ₗ[ℝ] Vec where
  toFun a := M.nablaR x a b c d
  map_add' := by
    intro a a'
    simp only [Lorentz.nablaR,D,map_add,add_apply,M.R_add_left,M.R_add_mid,M.R_add_right]
    abel
  map_smul' := by
    intro r a
    simp only [Lorentz.nablaR,D,map_smul,smul_apply,M.R_smul_left,M.R_smul_mid,M.R_smul_right,
      RingHom.id_apply,smul_add,smul_sub]

theorem Frame.divergence (h : Frame M x F) (hx : x ∈ M.domain)
    (hr : ContDiffAt ℝ 3 M.g x) (hv : M.IsVacuum) (b c d : Vec) :
    ∑ i, sign i * M.g x (M.nablaR x (F (axis i)) (F (axis i)) b d) c = 0 := by
  refine Eq.trans ?_ ((h.trace (drEnd M x c d b)).trans (M.vacuum_divergence hv hx hr c d b))
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (M.nablaR_exchange hx hr _ _ _ _ _)

theorem Gauge.push (h : Gauge M N Φ J U x) (hf : Frame M x F) :
    Frame N (Φ x) ((J x).comp F) := fun u v => (h.iso _ _).trans (hf u v)

/-- Principal derivative of the curvature gap, using the gauge to
identify the five slots. -/
def principal (M N : Lorentz) (Φ : Vec → Vec) (J : Vec → Matrix4) (x v a b c d : Vec) : ℝ :=
  N.g (Φ x) (N.nablaR (Φ x) (J x v) (J x a) (J x b) (J x d)) (J x c) -
    M.g x (M.nablaR x v a b d) c

theorem Gauge.principal_divergence (h : Gauge M N Φ J U x) (hf : Frame M x F)
    (hm : M.IsVacuum) (hn : N.IsVacuum) (b c d : Vec) :
    ∑ i, sign i * principal M N Φ J x (F (axis i)) (F (axis i)) b c d = 0 := by
  simp only [principal,mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (((h.push hf).divergence h.tgt h.tgtReg hn (J x b) (J x c)
    (J x d)).trans (hf.divergence h.src h.srcReg hm b c d).symm)

theorem Gauge.principal_cyclic (h : Gauge M N Φ J U x) (v a b c d : Vec) :
    principal M N Φ J x v a b c d + principal M N Φ J x a b v c d +
    principal M N Φ J x b v a c d = 0 := by
  have hm := congrArg (fun z => M.g x z c) (M.second_bianchi h.src h.srcReg v a b d)
  have hn := congrArg (fun z => N.g (Φ x) z (J x c))
    (N.second_bianchi h.tgt h.tgtReg (J x v) (J x a) (J x b) (J x d))
  simp only [map_add,add_apply,map_zero,zero_apply] at hm hn
  unfold principal
  linear_combination hn - hm

end Vacuum.Global.Restart
