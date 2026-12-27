module

public import Vacuum.Geometry.JetCurvature

/-! Launch bounds for all nine deviations, prior to the singular
weight on the transverse shear. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch.Trial

open Calc Filter Set Complex Shell
open scoped Topology ContDiff

variable {m n : ℕ}

def HasRotation (n m : ℕ) (F : Coefficients → ℂ) :=
  ∀ i : Slot, Close (base n) m (fun p x => F (Spin.coeff p.M p.E x (p.E i x)))
    (fun _ x => F (Spin.coeff spacetime field x (field i x)))

theorem a_cmp (h : m+1 ≤ n) : HasRotation n m Coefficients.A :=
  fun i => (((rotation h i 0 1).neg.div 2).div 2).complex ((rotation h i 2 3).neg.div 2)

theorem b_cmp (h : m+1 ≤ n) : HasRotation n m Coefficients.B :=
  fun i => ((rotation h i 0 2).div 2).complex ((rotation h i 0 3).div 2)

theorem c_cmp (h : m+1 ≤ n) : HasRotation n m Coefficients.C :=
  fun i => ((rotation h i 1 2).div 2).complex ((rotation h i 1 3).neg.div 2)

theorem HasRotation.direct {F : Coefficients → ℂ} (h : HasRotation n m F) :
    Close (base n) m (fun p x => onM p.M p.E x F)
      (fun _ x => onM spacetime field x F) :=
  (h 2).add ((Close.const _ _ I).mul (h 3))

theorem HasRotation.reverse {F : Coefficients → ℂ} (h : HasRotation n m F) :
    Close (base n) m (fun p x => onBarM p.M p.E x F)
      (fun _ x => onBarM spacetime field x F) :=
  (h 2).sub ((Close.const _ _ I).mul (h 3))

theorem conn_cmp (h : m+1 ≤ n) (i : Entry) :
    Close (base n) m (fun p => connectionField p.M p.E i)
      (fun _ => connectionField spacetime field i) := by
  cases i
  · exact a_cmp h 1
  · exact b_cmp h 1
  · exact c_cmp h 1
  · exact (a_cmp h).direct.sub (model _ _ polar_coeff.1)
  · have hb := (b_cmp h).direct
    simp only [Bm_entry] at hb
    exact hb
  · exact (c_cmp h).direct.sub (model _ _ rho_coeff)
  · exact (a_cmp h).reverse.sub (model _ _ polar_coeff.2)
  · exact (b_cmp h).reverse.add (model _ _ rho_coeff)
  have hc := (c_cmp h).reverse
  simp only [Cbar_entry] at hc
  exact hc

theorem connection (h : m+1 ≤ n) (i : Entry) :
    Close (base n) m (fun p => connectionField p.M p.E i) (fun _ _ => 0) := by
  apply (conn_cmp h i).congr (fun _ => EventuallyEq.rfl)
  exact fun p => (region_open.eventually_mem p.inside).mono fun _ hx =>
    (Reference.connection_zero hx i).symm

theorem drift (n : ℕ) (i j : Slot) :
    Close (base n) n (fun p x => ↑(frameError p.E i j x)) (fun _ _ => 0) := by
  have hh := RClose.sub (frame n i j)
    (show RClose (base n) n (fun _ x => field i x j) (fun _ x => field i x j) from
      fixed broad_compact compact_mem (fun x hx =>
        ofRealCLM.contDiff.contDiffAt.comp x ((coord j).contDiff.contDiffAt.comp x
          (field_regular (broad_patch hx).1 n i))))
  simpa only [RClose,sub_self,ofReal_zero,frameError] using hh

end Vacuum.Geometry.Spin.Spherical.Launch.Trial
