module

public import Vacuum.Geometry.LaunchVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At the first doubled interval the true cone determines the shift
and tilt on all incoming rays. Their ordinary launch jets pay for
both the old and the low conormal prices. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {M : Lorentz} {E : Tetrad} {f : Vec → ℝ} {z : Slopes}
  {m n : ℕ} {e c : ℝ} {x : Vec}

namespace First

variable (h : First n M E f z c e)
include h

theorem band : SignedBand (-c) (1/5) :=
  ⟨by linarith [h.outside],by linarith [h.inside],le_rfl,by norm_num⟩

theorem patch (m : ℕ) : SmoothPiece M E m (first c) :=
  h.smooth m (RatioBand.compact _ _) h.band.full

theorem tilt (m : ℕ) (hx : x ∈ first c) : TiltFrame m f z x := by
  refine ⟨(h.shift_smooth x hx).of_le (by simp),?_,h.fixed_tilt _ hx⟩
  have ht : Round.slope z = fun y => ↑(z 2 y) + ↑(z 3 y) * I := by
    funext y
    apply Complex.ext <;> simp [Round.slope]
  have hr (i : Slot) : ContDiffAt ℝ m (fun y => (↑(z i y) : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp _ ((h.slope_smooth _ hx i).of_le (by simp))
  rw [ht]
  exact (hr 2).add ((hr 3).mul contDiffAt_const)

def off (he : e ≤ 1) (hx : x ∈ first c) (hu : x 0 ≠ 0) : OffFront (n+3) :=
  ⟨M,E,x,first c,e,he,hx,hu,h.band.full,h.band.reaches,h.toNear,h.front⟩

end First

structure Sample (n : ℕ) where
  M : Lorentz
  E : Tetrad
  f : Vec → ℝ
  z : Slopes
  c : ℝ
  e : ℝ
  x : Vec
  first_data : First n M E f z c e
  small : e ≤ 1
  here : x ∈ first c

namespace Sample

def base (n : ℕ) : Table (Sample n) :=
  ⟨Sample.x,Sample.e,fun p => p.first_data.nonneg,Sample.small⟩

def trial (p : Sample n) : Trial (n+3) :=
  ⟨p.M,p.E,p.x,first p.c,p.e,p.small,p.here,
   first_broad p.first_data.outside p.here,p.first_data.toNear⟩

theorem mem (p : Sample n) : p.x ∈ broad := p.trial.compact_mem

theorem paid {F : Lorentz → Tetrad → Vec → ℝ}
    (h : Priced (Trial.base (n+3)) (fun p => F p.M p.E p.x)) :
    Priced (base n) (fun p => F p.M p.E p.x) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,hA,fun p => ha p.trial⟩

theorem shift (n : ℕ) :
    RClose (base n) (n+2) Sample.f (fun _ _ => 0) := by
  apply compare broad_compact mem _ (fun _ _ => contDiffAt_const)
  · intro p w hw
    simp only [sub_zero]
    exact p.first_data.shift_size _ p.here w hw
  exact fun p => (p.first_data.shift_smooth _ p.here).of_le (by simp)

theorem tilt (n : ℕ) {i : Slot} (hi : Horizontal i) :
    RClose (base n) (n+2) (fun p => p.z i) (fun _ _ => 0) := by
  apply compare broad_compact mem _ (fun _ _ => contDiffAt_const)
  · intro p w hw
    simp only [sub_zero]
    exact p.first_data.slope_size i hi _ p.here w hw
  exact fun p => (p.first_data.slope_smooth _ p.here i).of_le (by simp)

theorem lift (n : ℕ) :
    Close (base n) (n+2) (fun p => liftReal p.f) (fun _ _ => 0) := by
  have hh := shift n
  simp only [RClose,ofReal_zero] at hh
  exact hh

theorem complex_tilt (n : ℕ) :
    Close (base n) (n+2) (fun p => Round.slope p.z) (fun _ _ => 0) := by
  have hh := (tilt n (i:=2) (.inl rfl)).complex (tilt n (i:=3) (.inr rfl))
  exact hh

theorem tilt_price (hm : m ≤ n+1) :
    Priced (base n) (fun p => tiltSize m p.f p.z p.x) :=
  ((((lift n).of_le (show m ≤ n+2 by omega)).price mem).add
    (((lift n).of_le (show m+1 ≤ n+2 by omega)).price_angular mem)).add
      (((complex_tilt n).of_le (show m ≤ n+2 by omega)).price mem)

theorem angular (hm : m ≤ n+1) :
    Priced (base n) (fun p => incomingAngular m p.M p.E p.x) := by
  have hd : m+2 ≤ n+3 := by omega
  have hb := paid (F:=fun M E x => angularSum m (connectionField M E .Bbar) x)
    (Trial.angular_price hd .Bbar)
  have hs := paid (F:=fun M E x => angularSum m (connectionField M E .Bm) x)
    (Trial.angular_price hd .Bm)
  exact hb.add hs

end Sample
end Vacuum.Geometry.Spin.Spherical.Launch
