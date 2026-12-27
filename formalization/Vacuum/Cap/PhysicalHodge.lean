module

public import Vacuum.Cap.PairedCodazzi

/-! Uncommuted two-metric Codazzi estimates on the normalized angular
tiles. In the incoming estimate there is no undifferentiated trace cost.
In the outgoing estimate the two scalar components are kept together. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory
open scoped Topology ComplexConjugate

structure Face where
  M : Lorentz
  N : Lorentz
  E : Tetrad
  F : Tetrad

namespace Face

variable {P Q : Face} {x : Vec} {u v : ℝ}

def coherent (P Q : Face) (u v : ℝ) :=
  Atlas P.M Q.M P.E Q.E 0 u v ∧ Atlas P.N Q.N P.F Q.F 0 u v

def incoming (P : Face) : Scalar := Bm P.M P.E - Bm P.N P.F
def traceN (P : Face) : Scalar := incomingTrace P.M P.E - incomingTrace P.N P.F
def outgoing (P : Face) : Scalar := Cbar P.M P.E - Cbar P.N P.F
def traceL (P : Face) : Scalar := outgoingPair P.M P.E - outgoingPair P.N P.F
def source (P : Face) (a : Slot) : Scalar := rawSource P.M P.E a - rawSource P.N P.F a
def system (P : Face) (a : Slot) :=
  (physical P.M P.E a).difference (physical P.N P.F a)

theorem coherent.pair (h : coherent P Q u v) {a : Slot} (ha : Normal a) :
    Pair (P.system a) (Q.system a) 0 u v :=
  (h.1.pair ha).difference (h.2.pair ha)

theorem incoming_trace (h : OpticalAt P.M P.E x) (g : OpticalAt P.N P.F x) :
    angular (P.system 0).scalar x = angular P.traceN x := by
  have he : (P.system 0).scalar =ᶠ[𝓝 x] P.traceN := by
    filter_upwards [h.optical_near,g.optical_near] with y hy gy
    exact congrArg₂ HSub.hSub hy.scalarN_eq gy.scalarN_eq
  simpa only [base_angular] using angularSum_congr he 0

theorem incoming_bound {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q u v, onTile K u v → coherent P Q u v →
      both u v (full P.incoming) (full Q.incoming) ≤ C *
        (both u v (angular P.traceN) (angular Q.traceN) +
          both u v (square (P.source 0)) (square (Q.source 0))) := by
  obtain ⟨C,hC,hb⟩ := paired_incoming hc hk
  refine ⟨C,hC,fun P Q u v ht h => ?_⟩
  have hd := hb _ _ u v ht (h.pair (a:=0) (.inl rfl))
  have he : both u v (angular (P.system 0).scalar) (angular (Q.system 0).scalar) =
      both u v (angular P.traceN) (angular Q.traceN) := congrArg₂ HAdd.hAdd
    (setIntegral_congr_fun disk_measurable fun z _ =>
      incoming_trace (h.1.optical₁ z) (h.2.optical₁ z))
    (setIntegral_congr_fun disk_measurable fun z _ =>
      incoming_trace (h.1.optical₂ z) (h.2.optical₂ z))
  rw [he] at hd
  exact hd

theorem flip_angular {f : Scalar} (hf : ContDiffAt ℝ 1 f x) :
    angular f x = angular (fun y => conj (f y)) x := by
  have hh := angularSum_cnj (n:=0) (show ContDiffAt ℝ ↑(0+1:ℕ) f x by simpa using hf)
  simpa only [base_angular] using hh.symm

theorem outgoing_identification (h : Reserve P.M P.E 1 x) (g : Reserve P.N P.F 1 x) :
    angular (P.system 1).scalar x = angular P.traceL x ∧
    full (P.system 1).shear x = full P.outgoing x := by
  have he : P.traceL = fun y => conj ((P.system 1).scalar y) := by
    funext y
    simp [traceL,outgoingPair,system,physical,System.difference,scalarL_eq]
  have hu : P.outgoing = fun y => conj ((P.system 1).shear y) := by
    funext y
    simp [outgoing,system,physical,System.difference,shearL_eq]
  have hm : ContDiffAt ℝ 1 (P.system 1).scalar x :=
    ((shape_regular h 1).2.sub (shape_regular g 1).2).of_le (by norm_num)
  have hn : ContDiffAt ℝ 1 (P.system 1).shear x :=
    ((shape_regular h 1).1.sub (shape_regular g 1).1).of_le (by norm_num)
  rw [he,hu]
  refine ⟨flip_angular hm,?_⟩
  rw [full,full,flip_angular hn,square,square,normSq_conj]

theorem outgoing_bound {K : Set Vec} (hc : IsCompact K) (hk : K ⊆ Calc.patch) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q u v, onTile K u v → coherent P Q u v →
      both u v (angular P.traceL) (angular Q.traceL) ≤ C *
        (both u v (full P.outgoing) (full Q.outgoing) +
          both u v (square (P.source 1)) (square (Q.source 1))) := by
  obtain ⟨C,hC,hb⟩ := paired_outgoing hc hk
  refine ⟨C,hC,fun P Q u v ht h => ?_⟩
  have hd := hb _ _ u v ht (h.pair (a:=1) (.inr rfl))
  have hp (z : Point) := outgoing_identification (h.1.regular₁ z) (h.2.regular₁ z)
  have hq (z : Point) := outgoing_identification (h.1.regular₂ z) (h.2.regular₂ z)
  have he : both u v (angular (P.system 1).scalar) (angular (Q.system 1).scalar) =
      both u v (angular P.traceL) (angular Q.traceL) := congrArg₂ HAdd.hAdd
    (setIntegral_congr_fun disk_measurable fun z _ => (hp z).1)
    (setIntegral_congr_fun disk_measurable fun z _ => (hq z).1)
  have hf : both u v (full (P.system 1).shear) (full (Q.system 1).shear) =
      both u v (full P.outgoing) (full Q.outgoing) := congrArg₂ HAdd.hAdd
    (setIntegral_congr_fun disk_measurable fun z _ => (hp z).2)
    (setIntegral_congr_fun disk_measurable fun z _ => (hq z).2)
  rw [he,hf] at hd
  exact hd

end Face
end Vacuum.Cap.Comparison
