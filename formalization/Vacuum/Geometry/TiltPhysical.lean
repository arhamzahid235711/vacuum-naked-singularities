module

public import Vacuum.Geometry.TiltCommutation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Transport source controls for the incoming equations. In the
drift equation the physical c is estimated from c/u, precisely
as in (9). The subsequent angular estimate will use the dual
of the weaker |u/v|^(-5/6) integrating kernel.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

variable {n : ℕ} {x : Vec} {a : ℝ} {f : Signal n}

def Site.incoming (s : Site n) := incomingCost n s.M s.E s.x

def StepTerm (f : Signal n) :=
  Control n f (fun s => mag (-(5/6)) s.x * s.incoming)

theorem Site.lower_step (s : Site n) : s.curv n + 2*s.quadraticCost ≤ s.incoming :=
  s.drift_total (fun s => s.connection .Bbar) (fun s => Bm s.M s.E)

theorem Site.step_curv (s : Site n) : s.curv n ≤ s.incoming :=
  s.drift_curv (fun s => s.connection .Bbar) (fun s => Bm s.M s.E)

theorem Site.step_quadratic (s : Site n) : s.quadraticCost ≤ s.incoming :=
  s.drift_quadratic (fun s => s.connection .Bbar) (fun s => Bm s.M s.E)

theorem Site.step_nonneg (s : Site n) : 0 ≤ s.incoming :=
  (s.curv_nonneg _).trans s.step_curv

theorem Site.step_weight (s : Site n) : s.incoming ≤ mag (-(5/6)) s.x * s.incoming :=
  le_mul_of_one_le_left s.step_nonneg ((mag_zero s.x).symm.le.trans
    (mag_anti s.annular (by norm_num)))

theorem Quadratic.step (h : Quadratic f a) (ha : -(5/6) ≤ a) : StepTerm f :=
  (show Control n _ _ from h.drift (fun s => s.connection .Bbar)
    (fun s => Bm s.M s.E) ha).mono fun s => s.step_weight

theorem step_curvature (n : ℕ) : StepTerm (fun s : Site n => s.curvature 1) := by
  apply (slot_control n le_rfl 1).mono
  intro s
  simpa [curvatureExponent] using s.step_curv.trans s.step_weight

theorem CoeffBound.add {g : Signal n} (hf : CoeffBound f a) (hg : CoeffBound g a) :
    CoeffBound (fun s x => f s x + g s x) a :=
  ⟨(TwoLevels.high hf).add (TwoLevels.high hg),(TwoLevels.small hf).add (TwoLevels.small hg)⟩

theorem CoeffBound.scale (hf : CoeffBound f a) (z : ℂ) :
    CoeffBound (fun s x => z * f s x) a :=
  ⟨(TwoLevels.high hf).factor z,(TwoLevels.small hf).factor z⟩

theorem signed_velocity (n : ℕ) (i : Slot) :
    CoeffBound (fun s : Site n => fun x => (velocity s.E i 0 x : ℂ)) 0 := by
  unfold CoeffBound
  simp only [mag_zero,one_mul]
  exact velocity_levels n i 0

theorem c_control (n : ℕ) : CoeffBound (fun s : Site n => screenCoord s.E 0) 0 := by
  have hh := (signed_velocity n 2).add ((signed_velocity n 3).scale I)
  have hp : CoeffBound (fun (s : Site n) x =>
      U x * ((velocity s.E 2 0 x : ℂ) + I * ↑(velocity s.E 3 0 x))) 0 :=
    TwoLevels.smooth hh coeff.front
  apply hp.congr
  intro s
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (eventually_ne_nhds s.fields.off)] with y hy
  apply Complex.ext <;> simp [U,screenCoord,velocity,field] <;> field_simp

theorem step_trace (n : ℕ) : StepTerm (fun s : Site n => tracePhysical s.M s.E) := by
  have ht := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hs := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  exact Control.add ((ht.quadratic ht).step (by norm_num))
    ((hs.quadratic hs.cnj).step (by norm_num))

theorem step_boost (n : ℕ) : StepTerm (fun s : Site n => boostPhysical s.M s.E) := by
  have ht := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hs := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hh := boost_control n
  exact Control.sub (step_curvature n) (Control.add ((ht.quadratic hh).step (by norm_num))
    ((hs.quadratic hh.cnj).step (by norm_num)))

theorem step_drift (n : ℕ) : StepTerm (fun s : Site n => driftPhysical s.M s.E) := by
  have ht := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hs := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  have hh := c_control n
  exact Control.add ((ht.quadratic hh).step (by norm_num))
    ((hs.quadratic hh.cnj).step (by norm_num))

end Vacuum.Geometry.Spin.Spherical.Calc
