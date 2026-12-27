module

public import Vacuum.Geometry.DriftCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The error calculus in the two complex screen directions. A drift
bound is symmetric in the two shape entries. Both can therefore
use the same majorant upon subtraction, without a derivative of
the curvature comparison.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Round Complex Filter
open scoped Topology ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec}
  {f g h : Signal n} {a : ℝ}

theorem ClassicalAt.reserve (hp : ClassicalAt M E n x) : Reserve M E n x :=
  ⟨hp.toFrameTwo,hp.inside,hp.metric,hp.tetrad⟩

def DriftBound (f g h : Signal n) := Control n h (fun s => s.driftCost f g)

theorem DriftBound.swap (he : DriftBound f g h) : DriftBound g f h :=
  Control.mono he fun s => le_of_eq (by unfold Site.driftCost; rw [add_comm (s.anglesOf f)])

theorem Advected.md (hf : Advected f) (g : Signal n) :
    DriftBound f g (fun s x => mD (s.E-field) x (f s)) :=
  ((hf.push g 2).add ((hf.push g 3).factor I)).congr fun s =>
    (pushed_md s.fields _).symm

theorem Advected.bar (hf : Advected f) (g : Signal n) :
    DriftBound g f (fun s x => barMD (s.E-field) x (f s)) :=
  DriftBound.swap (f:=f) (g:=g) <|
    ((hf.push g 2).sub ((hf.push g 3).factor I)).congr fun s =>
      (pushed_bar s.fields _).symm

theorem Quadratic.drift (he : Quadratic h a) (f g : Signal n) (ha : -(5/6) ≤ a) :
    DriftBound f g h := by
  apply (show TwoLevels h _ _ from he).high.mono
  intro s
  exact (mul_le_mul_of_nonneg_right (mag_anti s.annular ha)
    (mul_nonneg (s.geom_nonneg _) (s.geom_nonneg _))).trans (s.drift_quadratic f g)

theorem Advected.incoming (n : ℕ) :
    Advected (fun s : Site n => s.connection .Bbar) := by
  have hb := entry_geometry n .Bbar (a:=-(1/3)) (by norm_num [Entry.exponent])
  exact ⟨fun s => s.fields.reserve.entry_regular _,(show TwoLevels _ _ _ from hb).small,
    (trace_vertical n).mono fun s => le_add_of_nonneg_left (s.curv_nonneg _)⟩

theorem Advected.shear (n : ℕ) :
    Advected (fun s : Site n => Bm s.M s.E) := by
  have hb := entry_geometry n .Bm (a:=-(1/3)) (by norm_num [Entry.exponent])
  exact ⟨fun s => s.fields.reserve.entry_regular .Bm,(show TwoLevels _ _ _ from hb).small,
    shear_vertical n⟩

theorem CoeffBound.sub (hf : CoeffBound f a) (hg : CoeffBound g a) :
    CoeffBound (fun s x => f s x - g s x) a :=
  ⟨Control.sub (TwoLevels.high hf) (TwoLevels.high hg),
   Control.sub (TwoLevels.small hf) (TwoLevels.small hg)⟩

theorem CoeffBound.congr (hf : CoeffBound f a) (he : ∀ s, f s =ᶠ[𝓝 s.x] g s) :
    CoeffBound g a :=
  ⟨Control.congr (TwoLevels.high hf) he,Control.congr (TwoLevels.small hf) he⟩

theorem CoeffBound.neg (hf : CoeffBound f a) :
    CoeffBound (fun s x => -f s x) a :=
  ⟨Control.neg (TwoLevels.high hf),Control.neg (TwoLevels.small hf)⟩

theorem boost_control (n : ℕ) : CoeffBound (fun s : Site n => boostPair s.M s.E) 0 := by
  have h := entry_geometry n .BL (a:=0) (by norm_num [Entry.exponent])
  exact h.neg.congr fun s => s.fields.optical.optical_near.mono fun _ hy => (boost_entry hy).symm

theorem spin_control (n : ℕ) :
    CoeffBound (fun (s : Site n) x => screenSpin s.M s.E x - polarSpin x) 0 := by
  have hm := entry_geometry n .Am (a:=0) (by norm_num [Entry.exponent])
  have hb := entry_geometry n .Abar (a:=0) (by norm_num [Entry.exponent])
  exact (hm.cnj.sub hb).congr fun _ => Eventually.of_forall fun _ => (spin_error ..).symm

end Vacuum.Geometry.Spin.Spherical.Calc
