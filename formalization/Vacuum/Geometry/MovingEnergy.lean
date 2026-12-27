module

public import Vacuum.Geometry.MovingBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both signed Gauss inequalities on one physical annulus. All
four angular windows come from the two chart presentations. Each
chart is measured only on the unit square. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

structure Side where
  M : Lorentz
  E : Tetrad
  f : Vec → ℝ
  z : Slopes

namespace Side

def clock (h : Side) (n : ℕ) (C : Cutoff) (a b t : ℝ) := clockFlux n C h.M h.E a b t
def pole (h : Side) (n : ℕ) (C : Cutoff) (t : ℝ) := signedFlux n C h.M h.E t
def mass (h : Side) (n : ℕ) (a b : ℝ) := annularMass n a b h.M h.E
def normal (h : Side) (n : ℕ) := normalMass n h.M h.E

end Side

structure Presentation (n : ℕ) (a b B η : ℝ) (h l : Side) : Prop where
  moving : Moving n h.M h.E h.f h.z a b B
  collar : Outer n h.M h.E h.f h.z a η
  charts : Window n h.M l.M h.E l.E a b

structure SignedStep (n : ℕ) (a b B η : ℝ) (h l : Side) : Prop where
  pos : 0 ≤ B
  small : η ≤ 1
  band : SignedBand a b
  left : Presentation n a b B η h l
  right : Presentation n a b B η l h

def topFlux (h l : Side) (n : ℕ) (C : Cutoff) (a b t : ℝ) :=
  h.clock n C a b t + l.clock n C a b t

def polarFlux (h l : Side) (n : ℕ) (C : Cutoff) (t : ℝ) :=
  h.pole n C t + l.pole n C t

def annularEnergy (h l : Side) (n : ℕ) (a b : ℝ) := h.mass n a b + l.mass n a b

namespace SignedStep

variable {n : ℕ} {a b B η : ℝ} {h l : Side} (s : SignedStep n a b B η h l)
include s

theorem reverse : SignedStep n a b B η l h :=
  ⟨s.pos,s.small,s.band,s.right,s.left⟩

theorem top_pos {t c : ℝ} (ht : t ∈ doubled) (hc : a ≤ c) (hb : c ≤ b) (C : Cutoff) :
    0 ≤ topFlux h l n C a c t := by
  have hw := part s.left.charts le_rfl hb hc
  exact add_nonneg (clock_nonneg hw.front ht C) (clock_nonneg hw.back ht C)

theorem volume_pos {c : ℝ} (hb : c ≤ b) : 0 ≤ annularEnergy h l n a c :=
  add_nonneg (s.left.moving.mass_nonneg le_rfl hb) (s.right.moving.mass_nonneg le_rfl hb)

theorem front_pos (C : Cutoff) : 0 ≤ polarFlux h l n C 0 :=
  add_nonneg
    (normalFlux_nonneg s.left.charts s.band s.left.moving.front s.right.moving.front C)
    (normalFlux_nonneg s.right.charts s.band s.right.moving.front s.left.moving.front C)

end SignedStep

theorem both_faces (hn : 8 ≤ n) :
    ∃ δ d A : ℝ, 0 < δ ∧ 0 < d ∧ 0 ≤ A ∧
      ∀ {a b B η h l}, SignedStep n a b B η h l → B ≤ δ →
      ∀ (C : Cutoff) (c : ℝ), c = 0 ∨ c = b →
        polarFlux h l n C c + topFlux h l n C a c 2 + d*C.μ*annularEnergy h l n a c ≤
        topFlux h l n C a c 1 + A*(η^2+B^4) := by
  obtain ⟨δ,d,A,hδ,hd,hA,ha⟩ := annular_current n hn
  obtain ⟨ρ,K,hρ,hK,hk⟩ := outer_flux (n:=n) (by omega)
  refine ⟨min δ ρ,d,A+2*K,lt_min hδ hρ,hd,by positivity,?_⟩
  intro a b B η h l s hb C c hc
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  have hs := s.band
  have hz : 0 ≤ c := by rcases hc with rfl|rfl; exact le_rfl; exact hs.zero.2
  have ht : c ≤ b := by rcases hc with rfl|rfl; exact hs.zero.2; exact le_rfl
  have hw := part s.left.charts le_rfl ht (hs.zero.1.trans hz)
  have hL := s.left.moving
  have hR := s.right.moving
  have he := ha hs.first hs.outer hz (ht.trans hs.last)
    hw.front hw.back hL.vacuum hR.vacuum hw.charts
    (fun _ hx => hL.fixed _ (narrower le_rfl ht hx))
    (fun _ hx => hR.fixed _ (narrower le_rfl ht hx))
    (hL.measured le_rfl ht) (hR.measured le_rfl ht) s.pos h₁ C
  have hp := hk hL.toStepBudget hR.toStepBudget hs s.left.charts
    s.left.collar s.right.collar s.small s.pos h₂ C c
  have hq := hk hR.toStepBudget hL.toStepBudget hs s.right.charts
    s.right.collar s.left.collar s.small s.pos h₂ C c
  rw [signed_face] at hp hq
  have hg {M E} (h : SmoothPiece M E n (window a b)) :
      annularFaces a c M (hierarchy n C M E) =
        signedFlux n C M E c - signedFlux n C M E a +
        (clockFlux n C M E a c 2 - clockFlux n C M E a c 1) := by
    rcases hc with rfl|rfl
    · exact negative_faces ..
    · exact annular_faces h hs C
  rw [hg s.left.charts.front,hg s.right.charts.front] at he
  unfold polarFlux topFlux annularEnergy Side.pole Side.clock Side.mass
  linarith only [he,hp,hq,mul_nonneg hA (sq_nonneg η)]

end Vacuum.Geometry.Spin.Spherical.Launch
