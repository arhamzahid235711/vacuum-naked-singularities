module

public import Vacuum.Global.TransportUnique
public import Vacuum.Global.AdapterCurvature

/-!
# Transported linear maps are isometries

The metric error is a bilinear form. Both transported slot terms
cancel from its derivative except for the source connection applied
to that same error. Straight transport uniqueness gives zero.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

abbrev Pairs := Fin 4 × Fin 4
abbrev Table := Pairs → ℝ

def metricError (M N : CoordinateData) (Φ : R4 → R4) (J : R4 → Matrix4) (x : R4) : Bilinear4 :=
  (((N.g (Φ x)).comp (J x)).flip.comp (J x)).flip - M.g x

def entries (b : Bilinear4) : Table := fun q => b (axis q.1) (axis q.2)

def metricField (M : CoordinateData) (U : R4) (z : R4 × Table) : Table :=
  fun q => ∑ i : Fin 4, (M.Γ z.1 U (axis q.1) i * z.2 (i,q.2) +
    M.Γ z.1 U (axis q.2) i * z.2 (q.1,i))

variable {M N : CoordinateData} {Φ H : R4 → R4} {J : R4 → Matrix4}
    {U x p : R4} {L : R4 → ℝ}

theorem metricError_apply (v w : R4) :
    metricError M N Φ J x v w = N.g (Φ x) (J x v) (J x w) - M.g x v w := rfl

theorem metricField_apply (b : Bilinear4) (q : Pairs) :
    metricField M U (x,entries b) q =
      b (M.Γ x U (axis q.1)) (axis q.2) + b (axis q.1) (M.Γ x U (axis q.2)) := by
  unfold metricField entries
  rw [Finset.sum_add_distrib]
  have h₁ (v w : R4) : b v w = ∑ i, v i * b (axis i) w := by
    conv_lhs => rw [← vec_expand v,map_sum]
    simp
  have h₂ (v w : R4) : b v w = ∑ i, w i * b v (axis i) := by
    conv_lhs => rw [← vec_expand w,map_sum]
    simp
  exact congrArg₂ HAdd.hAdd (h₁ _ _).symm (h₂ _ _).symm

theorem metricField_regular (U : R4) (b : Table) (hM : ContDiffAt ℝ 1 M.Γ x) :
    ContDiffAt ℝ 1 (metricField M U) (x,b) := by
  have h (v : R4) : ContDiffAt ℝ 1 (fun z : R4 × Table => M.Γ z.1 U v) (x,b) :=
    ((hM.comp _ contDiffAt_fst).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h₁ (i : Fin 4) (v : R4) := contDiffAt_pi.mp (h v) i
  have h₂ (q : Pairs) := contDiffAt_pi.mp
    (contDiffAt_snd (𝕜 := ℝ) (n := 1) (p := (x,b))) q
  apply contDiffAt_pi.mpr
  intro q
  unfold metricField
  apply ContDiffAt.sum
  intro i _
  exact ((h₁ i _).mul (h₂ _)).add ((h₁ i _).mul (h₂ _))

theorem slots (hΦ : DifferentiableAt ℝ Φ x) (hJ : DifferentiableAt ℝ J x)
    (h : solves U (rhs M N U) (fun y => (Φ y,J y)) x) (v : R4) :
    D U Φ x = J x U ∧ D U J x v = J x (M.Γ x U v) - N.Γ (Φ x) (J x U) (J x v) := by
  have he := h.2
  rw [(hΦ.hasFDerivAt.prodMk hJ.hasFDerivAt).fderiv] at he
  exact ⟨congrArg Prod.fst he,congrArg (fun q : IsometryJet.First => q.2 v) he⟩

theorem metricError_solves (hM : M.LeviAt x) (hN : N.LeviAt (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) (hJ : DifferentiableAt ℝ J x)
    (h : solves U (rhs M N U) (fun y => (Φ y,J y)) x) :
    solves U (metricField M U) (entries ∘ metricError M N Φ J) x := by
  have hc := hN.deriv.comp _ hΦ
  have hj (a : R4) : DifferentiableAt ℝ (fun y => J y a) x :=
    hJ.clm_apply (differentiableAt_const _)
  have hd (q : Pairs) : DifferentiableAt ℝ
      (fun y => entries (metricError M N Φ J y) q) x :=
    ((hc.clm_apply (hj _)).clm_apply (hj _)).fun_sub
      ((hM.deriv.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _))
  refine ⟨differentiableAt_pi.mpr hd,?_⟩
  change fderiv ℝ (fun y q => entries (metricError M N Φ J y) q) x U = _
  rw [fderiv_pi (φ := fun q y => entries (metricError M N Φ J y) q) hd]
  funext q
  let v := axis q.1
  let w := axis q.2
  change D U (fun y => metricError M N Φ J y v w) x =
    metricField M U (x,entries (metricError M N Φ J x)) q
  rw [metricField_apply]
  simp only [metricError_apply]
  change D U (fun y => (N.g ∘ Φ) y (J y v) (J y w) - M.g y v w) x = _
  rw [D_sub U ((hc.clm_apply (hj v)).clm_apply (hj w))
    ((hM.deriv.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)),
    D_apply₂ U hc (hj v) (hj w),D_apply₂_const U hM.deriv,D_comp U hN.deriv hΦ,
    D_apply_const U hJ,D_apply_const U hJ,(slots hΦ hJ h v).1,
    (slots hΦ hJ h v).2,(slots hΦ hJ h w).2]
  simp only [v,w,D,Function.comp_apply,hM.compat,hN.compat,map_sub,sub_apply]
  abel

theorem Guide.metric (h : Guide M N L U p H Φ J)
    (hl : transverse L U p) (hM : ∀ᶠ x in 𝓝 p, M.LeviAt x)
    (hN : ∀ᶠ x in 𝓝 (H p), N.LeviAt x) (hΓ : ContDiffAt ℝ 1 M.Γ p)
    (hh : ∀ᶠ x in 𝓝 p, L p < L x → IsometryJet M N H x) :
    ∀ᶠ x in 𝓝 p, ∀ v w, N.g (Φ x) (J x v) (J x w) = M.g x v w := by
  let B := entries ∘ metricError M N Φ J
  have ht : Tendsto Φ (𝓝 p) (𝓝 (H p)) := h.center ▸ h.pos.continuousAt.tendsto
  have hu : ∀ᶠ x in 𝓝 p, solves U (metricField M U) B x := by
    filter_upwards [hM,ht.eventually hN,h.pos.eventually (by norm_num),
      h.vel.eventually (by norm_num),h.eqn] with x hx hy ha hb he
    exact metricError_solves hx hy (ha.differentiableAt (by norm_num))
      (hb.differentiableAt (by norm_num)) he
  have hv : ∀ᶠ x in 𝓝 p, solves U (metricField M U) (fun _ => 0) x := by
    apply Eventually.of_forall
    intro x
    refine ⟨differentiableAt_const _,?_⟩
    rw [fderiv_const_apply]
    funext q
    simp [metricField]
  have he : ∀ᶠ x in 𝓝 p, L p < L x → B x = 0 := by
    filter_upwards [h.side,hh] with x hs hH hL
    funext q
    change metricError M N Φ J x (axis q.1) (axis q.2) = 0
    rw [metricError_apply,(hs hL).1,(hs hL).2,← (hH hL).metric_at,sub_self]
  filter_upwards [transport_unique hl (metricField_regular _ _ hΓ) hu hv he] with x hx v w
  rw [← sub_eq_zero,← metricError_apply]
  have h₀ (i j : Fin 4) : metricError M N Φ J x (axis i) (axis j) = 0 :=
    congrFun hx (i,j)
  rw [← vec_expand v,← vec_expand w,map_sum]
  simp [map_sum,h₀]

end Vacuum.Global.Restart
