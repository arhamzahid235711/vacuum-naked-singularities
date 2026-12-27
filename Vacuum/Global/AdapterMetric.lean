module

public import Vacuum.Geometry.Connection
public import Vacuum.Global.NormalLength

/-!
# Compatibility of the local and global metric languages

These constructions use the same four-dimensional vector space,
signature and Levi-Civita connection. The time orientation is extra
data on a local Lorentz metric. In the reverse direction the C¹
Christoffels of a physical chart imply C² regularity of its metric.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global
open Geometry

theorem minkowski_eq_mink (u v : R4) : Geometry.minkowski u v = mink u v := by
  simp [minkowski_apply,Fin.sum_univ_four,Geometry.sign,mink]

theorem lorentzian_iff_frame (g : Bilinear4) : Lorentzian g ↔
    ∃ E : Vec ≃L[ℝ] Vec, ∀ u v, g (E u) (E v) = Geometry.minkowski u v := by
  simp only [Lorentzian,minkowski_eq_mink]

theorem lorentz_signature (M : Lorentz) {x : Vec} (hx : x ∈ M.domain) :
    Lorentzian (M.g x) := (lorentzian_iff_frame _).mpr (M.tetrad x hx)

/-- An orientation on a classical spacetime chart. -/
structure Oriented (M : Lorentz) (T : Vec → Vec) : Prop where
  cont : ContinuousOn T M.domain
  time : ∀ x ∈ M.domain, M.g x (T x) (T x) < 0

def orientedData (M : Lorentz) (T : Vec → Vec) : CoordinateData := ⟨M.g,T,M.Γ⟩

theorem Oriented.regular {M : Lorentz} {T : Vec → Vec} (h : Oriented M T)
    {x : Vec} (hx : x ∈ M.domain) :
    (orientedData M T).LeviAt x ∧ ContDiffAt ℝ 1 (orientedData M T).Γ x :=
  ⟨⟨⟨(M.regular x hx).continuousAt, h.cont.continuousAt (M.isOpen.mem_nhds hx),
      (M.Γ_c1 hx).continuousAt,lorentz_signature M hx,h.time x hx⟩,
    M.g_diff hx,M.Γ_symm hx,M.compatibility hx⟩,M.Γ_c1 hx⟩

namespace CoordinateData
variable {D : CoordinateData} {U : Set R4} {x : R4}

local instance : NormedAddCommGroup (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := R4) (F := Bilinear4)
local instance : NormedSpace ℝ (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := R4) (F := Bilinear4)

/-- The differentiated compatibility identity controls one derivative of
the metric in terms of the metric and the Christoffels. -/
theorem compat_regular (hU : U ∈ 𝓝 x) (hL : ∀ y ∈ U, D.LeviAt y)
    {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n D.g x) (hΓ : ContDiffAt ℝ n D.Γ x) :
    ContDiffAt ℝ n (fderiv ℝ D.g) x := by
  refine Lorentz.regular_by_eval (W := Bilinear4) (A := fderiv ℝ D.g) ?_
  intro a
  refine Lorentz.regular_by_eval (W := Covec) (A := fun y => fderiv ℝ D.g y a) ?_
  intro b
  refine Lorentz.regular_by_eval (W := ℝ) (A := fun y => fderiv ℝ D.g y a b) ?_
  intro c
  have hb : ContDiffAt ℝ n (fun y => D.Γ y a b) x :=
    (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hc : ContDiffAt ℝ n (fun y => D.Γ y a c) x :=
    (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine (((hg.clm_apply hb).clm_apply (contDiffAt_const (c := c))).add
    ((hg.clm_apply (contDiffAt_const (c := b))).clm_apply hc)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  exact (hL y hy).compat _ _ _

theorem metric_c1 (hU : U ∈ 𝓝 x) (hL : ∀ y ∈ U, D.LeviAt y) :
    ContDiffAt ℝ 1 D.g x := by
  have hg : ContDiffAt ℝ 0 D.g x := contDiffAt_zero.mpr
    ⟨U,hU,fun y hy => (hL y hy).metric.continuousWithinAt⟩
  have hΓ : ContDiffAt ℝ 0 D.Γ x := contDiffAt_zero.mpr
    ⟨U,hU,fun y hy => (hL y hy).symbol.continuousWithinAt⟩
  have h := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := D.g) (x := x) (n := 0)
  simp only [Nat.cast_zero, zero_add] at h
  exact h.mpr ⟨_,⟨U,hU,fun y hy => (hL y hy).deriv.hasFDerivAt⟩,compat_regular hU hL hg hΓ⟩

theorem metric_c2 (hU : U ∈ 𝓝 x) (hL : ∀ y ∈ U, D.LeviAt y)
    (hΓ : ContDiffAt ℝ 1 D.Γ x) : ContDiffAt ℝ 2 D.g x := by
  have h := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := D.g) (x := x) (n := 1)
  norm_num at h
  exact h.mpr ⟨_,⟨U,hU,fun y hy => (hL y hy).deriv.hasFDerivAt⟩,
    compat_regular hU hL (metric_c1 hU hL) hΓ⟩

def toLorentz (D : CoordinateData) (U : Set R4) (hU : IsOpen U)
    (hL : ∀ y ∈ U, D.LeviAt y ∧ ContDiffAt ℝ 1 D.Γ y) : Lorentz where
  domain := U
  isOpen := hU
  g := D.g
  regular := fun y hy => metric_c2 (hU.mem_nhds hy) (fun z hz => (hL z hz).1) (hL y hy).2
  tetrad := fun y hy => (lorentzian_iff_frame _).mp (hL y hy).1.signature

variable {hU : IsOpen U} {hL : ∀ y ∈ U, D.LeviAt y ∧ ContDiffAt ℝ 1 D.Γ y}

theorem toLorentz_oriented : Oriented (D.toLorentz U hU hL) D.T :=
  ⟨fun y hy => (hL y hy).1.time.continuousWithinAt, fun y hy => (hL y hy).1.orient⟩

theorem toLorentz_symbol (hx : x ∈ U) :
    (D.toLorentz U hU hL).Γ x = D.Γ x := by
  let M := D.toLorentz U hU hL
  have hm := (toLorentz_oriented (D := D) (hU := hU) (hL := hL)).regular hx
  have h : IsometryJet D (orientedData M D.T) id x := by
    refine ⟨(hL x hx).1,hm.1,contDiffAt_id,?_,?_⟩
    · exact Eventually.of_forall fun _ _ _ => by simp [orientedData,M,toLorentz]
    simpa [orientedData,M,toLorentz] using (hL x hx).1.orient
  have hz : fderiv ℝ (id : R4 → R4) = fun _ => ContinuousLinearMap.id ℝ R4 := by
    ext; simp
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  simpa [hz,orientedData,M] using h.connection a b

end CoordinateData

namespace PhysicalAtlas
variable {X P I : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (A : PhysicalAtlas X P I) (i : I)

def lorentz : Lorentz :=
  (A.data i).toLorentz (A.base i).target (A.base i).open_target (A.regular i)

theorem lorentz_oriented : Oriented (A.lorentz i) (A.data i).T :=
  CoordinateData.toLorentz_oriented

theorem lorentz_symbol {x : R4} (hx : x ∈ (A.base i).target) :
    (A.lorentz i).Γ x = (A.data i).Γ x :=
  CoordinateData.toLorentz_symbol hx

end PhysicalAtlas
end Vacuum.Global
