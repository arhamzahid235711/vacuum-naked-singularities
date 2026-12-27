module

public import Vacuum.Cylinder.EnergyLimit

/-!
# Encoding a variable space-time background in an autonomous symmetric system
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Cylinder
open Repair Repair.Wave Metric
open scoped ContDiff

/- Work on a unit box centred at a fixed event. The state contains the
displacements in space and time, the length unit and the amplitude.
They will be initialized to small affine data. Linearizing the source
in the perturbation keeps the enlarged law smooth through amplitude
zero. No smallness of the background itself is used. -/

variable {ι : Type} [Fintype ι]

structure System (ι : Type) where
  A : Index → ι → ι → Event × State ι → ℝ
  B : ι → ι → Event × State ι → ℝ

namespace System

variable (S : System ι)

def localAt (p : Event) :=
  ∀ᶠ z in 𝓝 (p,(0 : State ι)),
    (∀ k i j, ContDiffAt ℝ ∞ (S.A k i j) z ∧ S.A k i j z = S.A k j i z) ∧
    ∀ i j, ContDiffAt ℝ ∞ (S.B i j) z

def source (p : Event) (u : State ι) (i : ι) := ∑ j, S.B i j (p,u) * u j

def rhs (p : Event) (U : Wave.Field ι) (i : ι) (x : Space) :=
  (∑ j, ∑ k, S.A k i j (p,atPoint U x) * diff k (U j) x) +
    S.source p (atPoint U x) i

abbrev Extra := Bool ⊕ Option Index
abbrev Bundle (ι : Type) := ι ⊕ Extra

def step (u : State (Bundle ι)) := u (.inr (.inl false))
def factor (u : State (Bundle ι)) := u (.inr (.inl true))
def position (u : State (Bundle ι)) : Space := WithLp.toLp 2 fun k => u (.inr (.inr (some k)))
def time (u : State (Bundle ι)) := u (.inr (.inr none))
def actual (u : State (Bundle ι)) : State ι := fun j => factor u * u (.inl j)
def lift (p : Event) (u : State (Bundle ι)) :=
  (p + (time u,position u),actual u)

omit [Fintype ι] in
@[simp] theorem lift_zero (p : Event) : lift p (0 : State (Bundle ι)) = (p,0) := by
  have he : position (0 : State (Bundle ι)) = 0 := by ext; rfl
  simp [lift,time,he]
  ext; simp [actual,factor]

theorem coord (i : Bundle ι) : ContDiff ℝ ∞ (fun u : State (Bundle ι) => u i) :=
  contDiff_apply ℝ _ _

theorem smooth_position : ContDiff ℝ ∞ (position (ι := ι)) := by
  let M : Space ≃L[ℝ] (Index → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  have h : ContDiff ℝ ∞ (fun u : State (Bundle ι) => fun k : Index => u (.inr (.inr (some k)))) :=
    contDiff_pi.mpr fun _ => coord _
  exact M.symm.contDiff.comp h

theorem smooth_lift (p : Event) : ContDiff ℝ ∞ (lift (ι := ι) p) := by
  have ht : ContDiff ℝ ∞ (time (ι := ι)) := coord _
  have ha : ContDiff ℝ ∞ (actual (ι := ι)) := by
    rw [contDiff_pi]
    exact fun i => (coord (.inr (.inl true))).mul (coord (.inl i))
  exact (contDiff_const.add (ht.prodMk smooth_position)).prodMk ha


def principal (p : Event) (k : Index) : Bundle ι → Bundle ι → State (Bundle ι) → ℝ
  | .inl i, .inl j => fun u => S.A k i j (lift p u)
  | _, _ => fun _ => 0

def forcing (p : Event) : Bundle ι → State (Bundle ι) → ℝ
  | .inl i => fun u => step u * ∑ j, S.B i j (lift p u) * u (.inl j)
  | .inr (.inr none) => step
  | _ => fun _ => 0

omit [Fintype ι] in
theorem principal_left (p : Event) (k : Index) (i : Extra) (j : Bundle ι) (u) :
    S.principal p k (.inr i) j u = 0 := by cases j <;> rfl

omit [Fintype ι] in
theorem principal_right (p : Event) (k : Index) (i : Bundle ι) (j : Extra) (u) :
    S.principal p k i (.inr j) u = 0 := by cases i <;> rfl

theorem forcing_zero (p : Event) (i : Bundle ι) : S.forcing p i 0 = 0 := by
  rcases i with i|h
  · simp [forcing,step]
  rcases h with h|(_|_) <;> rfl

variable {S} {p : Event}

def valid (S : System ι) (p : Event) (r : ℝ) : Prop :=
  0 < r ∧ ∀ u : State (Bundle ι), ‖u‖ ≤ r →
    (∀ k i j, ContDiffAt ℝ ∞ (S.A k i j) (lift p u) ∧
      S.A k i j (lift p u) = S.A k j i (lift p u)) ∧
    ∀ i j, ContDiffAt ℝ ∞ (S.B i j) (lift p u)

theorem localAt.valid_radius (h : S.localAt p) : ∃ r, S.valid p r := by
  have ht := (smooth_lift (ι := ι) p).continuous.continuousAt (x := 0) |>.tendsto
  rw [lift_zero] at ht
  obtain ⟨r,hr,hv⟩ := Metric.mem_nhds_iff.mp (ht.eventually h)
  refine ⟨r/2,half_pos hr,fun u hu => hv ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact hu.trans_lt (half_lt_self hr)

variable {r : ℝ}

def valid.law (h : S.valid p r) : Law (Bundle ι) r where
  A := S.principal p
  B := S.forcing p
  radius := h.1
  regularA := by
    intro k i j
    constructor
    intro u hu
    rcases i with i|i <;> rcases j with j|j
    · exact ((h.2 u hu).1 k i j).1.comp u (smooth_lift p).contDiffAt
    all_goals exact contDiffAt_const
  regularB := by
    intro i
    constructor
    intro u hu
    rcases i with i|h'
    · have hs : ContDiffAt ℝ ∞ step u := (coord _).contDiffAt
      exact hs.mul (ContDiffAt.sum (s := Finset.univ) fun j _ =>
        (((h.2 u hu).2 i j).comp u (smooth_lift p).contDiffAt).mul (coord _).contDiffAt)
    rcases h' with j|(_|_)
    · exact contDiffAt_const
    · exact (coord _).contDiffAt
    · exact contDiffAt_const
  zero := S.forcing_zero p
  symmetric := by
    intro k i j u hu
    rcases i with i|i <;> rcases j with j|j
    · exact ((h.2 u hu).1 k i j).2
    all_goals rfl

end System
end Vacuum.Cylinder
