module

public import Vacuum.Geometry.CollarGauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full shifted and tilted coefficient array on the collar.
Only the pre-shift components use ordinary C^k bounds. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Complex Round MeasureTheory Shell
open scoped Topology ContDiff

variable {P : Type*} {n k : ℕ} {s : Ledger P n} {b c : Bool}
    {F G : P → Vec → ℝ}

abbrev RTame (s : Ledger P n) (b : Bool) (F : P → Vec → ℝ) :=
  Tame s n 0 b (fun p x => (↑(F p x) : ℂ))

namespace RTame

theorem const (s : Ledger P n) (c : ℝ) :
    RTame s false (fun _ _ => c) :=
  Tame.const s n 0 c

theorem add (h : RTame s b F) (l : RTame s b G) :
    RTame s b (fun p x => F p x+G p x) := by
  unfold RTame at *
  simpa only [ofReal_add] using h.add l

theorem neg (h : RTame s b F) :
    RTame s b (fun p x => -F p x) := by
  unfold RTame at *
  simpa only [ofReal_neg] using h.neg

theorem sub (h : RTame s b F) (l : RTame s b G) :
    RTame s b (fun p x => F p x-G p x) := by
  unfold RTame at *
  simpa only [ofReal_sub] using h.sub l

theorem mul (h : RTame s b F) (l : RTame s c G) :
    RTame s (b || c) (fun p x => F p x*G p x) := by
  unfold RTame at *
  simpa only [ofReal_mul] using h.mul l le_rfl

theorem div (h : RTame s b F) (c : ℝ) : RTame s b (fun p x => F p x/c) := by
  simpa only [div_eq_mul_inv,Bool.or_false] using h.mul (RTame.const s c⁻¹)

theorem sum {ι : Type*} (J : Finset ι) {a : ι → P → Vec → ℝ}
    (h : ∀ i ∈ J, RTame s b (a i)) :
    RTame s b (fun p x => ∑ i ∈ J, a i p x) := by
  unfold RTame at *
  simpa only [ofReal_sum] using Tame.sum J (a:=fun i p x => ↑(a i p x)) h

theorem complex (h : RTame s b F) (l : RTame s b G) :
    Tame s n 0 b (fun p x => ⟨F p x,G p x⟩) := by
  have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = ↑a + I * ↑b := by apply Complex.ext <;> simp
  simp only [he]
  exact Tame.add h ((Tame.const s n 0 I).mul l le_rfl)

theorem congr (h : RTame s b F) (he : ∀ p, G p =ᶠ[𝓝 (s.x p)] F p) :
    RTame s b G := Tame.congr h fun p => (he p).mono fun _ hy => congrArg _ hy

end RTame

namespace CollarPoint

theorem mix_bound (n : ℕ) (i a : Slot) :
    RTame (ledger n) false (fun p => mix p.z i a) := by
  have hz {i : Slot} (h : Horizontal i) : RTame (ledger n) false (fun p => p.z i) :=
    slope_bound n h
  have h₂ := hz (i:=2) (.inl rfl)
  have h₃ := hz (i:=3) (.inr rfl)
  have hc := RTame.const (ledger n)
  rcases show i=0 ∨ i=1 ∨ Horizontal i by unfold Horizontal; fin_cases i <;> decide with rfl|rfl|hi
  · exact hc _
  · exact (((hc _).add (((hc 2).mul h₂).mul (hc _))).add
      (((hc 2).mul h₃).mul (hc _))).add (((h₂.mul h₂).add (h₃.mul h₃)).mul (hc _))
  have h₀ : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  have h₁ : i ≠ 1 := by rcases hi with rfl|rfl <;> decide
  have hm : ∀ z : Slopes, mix z i a = fun x => axis i a + z i x*axis 0 a :=
    fun _ => by funext; simp [mix,h₀,h₁]
  simp only [hm]
  exact (hc _).add ((hz hi).mul (hc _))

theorem raw_bound {H : Trial (n+3) → Scalar}
    (h : Close (Trial.base (n+3)) n H (fun _ _ => 0)) :
    Tame (ledger n) n 0 true (fun p => H p.rawTrial ∘ shiftMap p.f) := by
  let l : Ledger (Trial (n+3)) n := ⟨Trial.base _,fun _ => 1,fun _ => le_rfl⟩
  have hb := OrdinaryPrice.small (s:=l) h
  have he : OrdinaryPrice (ledger n) Raw n true (fun p => H p.rawTrial) := by
    refine ⟨fun p => h.first p.rawTrial,?_⟩
    intro w hw
    obtain ⟨A,hA,ha⟩ := hb.bound w hw
    exact ⟨A,hA,fun p => ha p.rawTrial⟩
  exact he.compose (substitution n) le_rfl

theorem raw_error {H : Trial (n+3) → Scalar} {J : Trial (n+3) → Scalar}
    (h : Close (Trial.base (n+3)) n H J) :
    Tame (ledger n) n 0 true (fun p x => H p.rawTrial (shiftMap p.f x) -
      J p.rawTrial (shiftMap p.f x)) := by
  have hh : Close (Trial.base (n+3)) n J J := by
    refine ⟨h.second,h.second,?_⟩
    intro w hw
    obtain ⟨A,hA,ha⟩ := h.bound w hw
    exact Cost.from_model hA (fun p => (ha p).2.1)
      (fun p => by simpa using (Trial.base _).pos p)
  have hz := h.sub hh
  simp only [sub_self] at hz
  exact raw_bound hz

theorem raw_curvature (n : ℕ) (i j k l : Slot) :
    RTame (ledger n) true (fun p x => components p.N p.Y (shiftMap p.f x) i j k l) := by
  let H (p : Trial (n+3)) (x : Vec) : ℂ := ↑(components p.M p.E x i j k l)
  have hh : Close (Trial.base (n+3)) n H (fun _ _ => 0) := by
    apply Close.congr (Trial.curvature (show n+2 ≤ n+3 by omega) i j k l)
      (fun _ => EventuallyEq.rfl)
    intro p
    filter_upwards [region_open.eventually_mem p.inside] with x hx
    simp [components,Lorentz.rm,flat_curvature hx]
  exact raw_bound hh

end CollarPoint
end Vacuum.Geometry.Spin.Spherical.Launch
