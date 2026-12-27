module

public import Vacuum.Global.SpacelikeRestart

/-!
# Vacuum on a regular oriented ambient atlas

The vacuum condition is imposed on the actual metric, with its own
Levi-Civita curvature. The chart symbols used for causal geometry agree
with those coefficients, and the metric has the required regularity.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global
open Geometry

namespace CoordinateData

local instance : NormedAddCommGroup (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := R4) (F := Bilinear4)
local instance : NormedSpace ℝ (R4 →L[ℝ] Bilinear4) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := R4) (F := Bilinear4)

theorem metric_c3 {D : CoordinateData} {U : Set R4} {x : R4}
    (hU : U ∈ 𝓝 x) (hL : ∀ y ∈ U, D.LeviAt y)
    (hΓ : ContDiffAt ℝ 2 D.Γ x) : ContDiffAt ℝ 3 D.g x := by
  have h := contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := D.g) (x := x) (n := 2)
  norm_num at h
  exact h.mpr ⟨_,⟨U,hU,fun y hy => (hL y hy).deriv.hasFDerivAt⟩,
    compat_regular hU hL (metric_c2 hU hL (hΓ.of_le (by norm_num))) hΓ⟩

end CoordinateData

variable {X Y I J P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  {M : Ambient X I} {N : Ambient Y J} {A : PhysicalAtlas X P I} {i : I} {j : J}
  {p : Vec} {Φ : Vec → Vec}

namespace Ambient

def SymbolsC1.chart (h : M.SymbolsC1) (i : I) : Lorentz :=
  (M.data i).toLorentz (M.base i).target (M.base i).open_target
    (fun x hx => ⟨M.regular _ _ hx,h _ x hx⟩)

theorem SymbolsC1.oriented (h : M.SymbolsC1) (i : I) : Oriented (h.chart i) (M.data i).T :=
  CoordinateData.toLorentz_oriented

theorem SymbolsC1.coefficients (h : M.SymbolsC1) (hp : p ∈ (M.base i).target) :
    (h.chart i).Γ p = (M.data i).Γ p :=
  CoordinateData.toLorentz_symbol hp

theorem SymbolsC3.metric (h : M.SymbolsC3) (hp : p ∈ (M.base i).target) :
    ContDiffAt ℝ 3 (M.data i).g p :=
  CoordinateData.metric_c3 ((M.base i).open_target.mem_nhds hp) (M.regular i)
    ((h i p hp).of_le (by norm_num))

def SymbolsC1.vacuum (h : M.SymbolsC1) : Prop := ∀ i, (h.chart i).IsVacuum

theorem SymbolsC1.charts (hM : M.SymbolsC1) (hN : N.SymbolsC1)
    (hx : p ∈ (M.base i).target) (hy : Φ p ∈ (N.base j).target) :
    IsometryJet (M.data i) (N.data j) Φ p ↔
      IsometryJet (orientedData (hM.chart i) (M.data i).T)
        (orientedData (hN.chart j) (N.data j).T) Φ p := by
  constructor
  · intro h
    exact ⟨((hM.oriented i).regular hx).1,((hN.oriented j).regular hy).1,h.reg,h.metric,h.future⟩
  intro h
  exact ⟨M.regular _ _ hx,N.regular _ _ hy,h.reg,h.metric,h.future⟩

end Ambient

theorem PhysicalAtlas.ambient_vacuum (h : A.ambient.SymbolsC1) :
    h.vacuum ↔ A.IsVacuum := Iff.rfl

end Vacuum.Global
