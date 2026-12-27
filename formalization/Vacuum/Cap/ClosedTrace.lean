module

public import Vacuum.Cap.TraceIdentity
public import Vacuum.Cap.FrontPass

/-!
At the four corners, the poles, and the two end scales we recover
every shared tangential jet from equality of values alone. We use
only the closed physical face, with no rule for values outside it.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Set Filter Topology Comparison

namespace Base

def ray (x : Vec) (t : ℝ) : Vec := (1-t) • x + t • ![0,3/2,0,0]

def center : Set Vec := {x | x 1 ∈ Ioo 1 2 ∧
    x 2 ∈ Ioo (-1) 1 ∧ x 3 ∈ Ioo (-1) 1}

theorem open_center : IsOpen center :=
  (isOpen_Ioo.preimage (continuous_apply 1)).inter
    ((isOpen_Ioo.preimage (continuous_apply 2)).inter (isOpen_Ioo.preimage (continuous_apply 3)))

variable {x : Vec} {t : ℝ}

theorem squeeze {a b r m : ℝ} (ha : r ∈ Icc a b) (hm : m ∈ Ioo a b)
    (ht : t ∈ Ioo 0 1) : (1-t)*r + t*m ∈ Ioo a b := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr ht.2.le),
      mul_lt_mul_of_pos_left hm.1 ht.1]
  linarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2.le),
    mul_lt_mul_of_pos_left hm.2 ht.1]

theorem project (hx : x ∈ center) : slice true 0 x ∈ working := by
  rw [working,RatioBand.strip_iff,slice_true_zero,slice_true_other _ _ 1 (by decide),
    slice_true_other _ _ 2 (by decide),slice_true_other _ _ 3 (by decide),zero_div]
  exact ⟨Ioo_subset_Icc_self hx.1,by constructor <;> norm_num,
    Ioo_subset_Icc_self hx.2.1,Ioo_subset_Icc_self hx.2.2⟩

theorem center_mem (hx : x ∈ center) (hu : x 0 = 0) : x ∈ working := by
  have ht := project hx
  rwa [← hu,slice_self] at ht

theorem open_face (hx : x ∈ working) (hu : x 0 = 0) (ht : t ∈ Ioo 0 1) :
    ray x t ∈ center ∧ ray x t 0 = 0 := by
  obtain ⟨hv,_,hp,hq⟩ := RatioBand.strip_iff.mp hx
  refine ⟨⟨squeeze hv (m:=3/2) (by constructor <;> norm_num) ht,
    squeeze hp (m:=0) (by constructor <;> norm_num) ht,
    squeeze hq (m:=0) (by constructor <;> norm_num) ht⟩,?_⟩
  simp [ray,hu]

theorem approaching (x : Vec) : Tendsto (ray x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  have hh : Continuous (ray x) := by unfold ray; fun_prop
  simpa [ray] using hh.continuousAt.continuousWithinAt
    (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto

end Base

theorem Settled.closed_jet {k m : ℕ} {F G : ℕ → Vec → ℝ} {w : List Slot}
    (hf : ∀ x ∈ working, Settled true k F x)
    (hg : ∀ x ∈ working, Settled true m G x)
    (he : ∀ x ∈ working, x 0 = 0 → profileAt F [] x = profileAt G [] x)
    (hk : Admits true k w) (hm : Admits true m w)
    (x : Vec) (hx : x ∈ working) (hu : x 0 = 0) :
    profileAt F w x = profileAt G w x := by
  have hi (z : Vec) (hz : z ∈ Base.center) (h₀ : z 0 = 0) :
      profileAt F w z = profileAt G w z := by
    have hv := Base.center_mem hz h₀
    rw [← (hf _ hv).slice hk,← (hg _ hv).slice hm,h₀]
    apply Ordinary.jet_germ
    exact (Base.open_center.eventually_mem hz).mono fun _ hs =>
      he _ (Base.project hs) (slice_true_zero ..)
  have hp := Base.approaching x
  apply tendsto_nhds_unique_of_eventuallyEq
    (((hf x hx).continuous hk).tendsto.comp hp)
    (((hg x hx).continuous hm).tendsto.comp hp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact hi _ (Base.open_face hx hu ht).1 (Base.open_face hx hu ht).2

variable {M N : ℕ → Lorentz} {E H : ℕ → Tetrad} {k l : ℕ} {U V : Set Vec}
    {L R : Lorentz} {A B : Tetrad}

def Shared (M : ℕ → Lorentz) (E : ℕ → Tetrad) (N : ℕ → Lorentz) (H : ℕ → Tetrad) :=
  ∀ x ∈ working, x 0 = 0 → ∀ t, traceJet M E t [] x = traceJet N H t [] x

theorem Shared.all (he : Shared M E N H)
    (hf : Crossed M E k working) (hg : Crossed N H l working)
    {w : List Slot} (hk : Admits true k w) (hl : Admits true l w)
    (x : Vec) (hx : x ∈ working) (hu : x 0 = 0) (t : U1) :
    traceJet M E t w x = traceJet N H t w x := by
  apply Complex.ext
  · exact Settled.closed_jet (fun y hy => hf.traces y hy t false)
      (fun y hy => hg.traces y hy t false)
      (fun y hy hz => congrArg Complex.re (he y hy hz t)) hk hl x hx hu
  exact Settled.closed_jet (fun y hy => hf.traces y hy t true)
    (fun y hy => hg.traces y hy t true)
    (fun y hy hz => congrArg Complex.im (he y hy hz t)) hk hl x hx hu

structure Lens (M : ℕ → Lorentz) (E : ℕ → Tetrad) (k : ℕ)
    (U : Set Vec) (L : Lorentz) (A : Tetrad) : Prop where
  level : 1 ≤ k
  zone : ∀ x ∈ working, x 0 ≠ 0 → x ∈ U
  realized : Realized M E k U L A
  traces : Crossed M E k working

theorem Crossed.reduce (h : Crossed M E k V) (hv : U ⊆ V) (hl : l ≤ k) :
    Crossed M E l U := by
  constructor
  intro x hx t j
  obtain ⟨S,hx',g,hg⟩ := h.traces x (hv hx) t j
  have hp (w : List Slot) (hw : Admits true l w) : Admits true k w := ⟨hw.1.trans hl,hw.2⟩
  refine ⟨S,hx',g,⟨hg.bounds.openSet,?_,fun w hw => hg.bounds.bound w (hp w hw)⟩,
    fun w hw => hg.tends w (hp w hw)⟩
  exact hg.bounds.regular.mono fun _ hj x hx =>
    (hj x hx).of_le (Nat.cast_le.mpr (Nat.add_le_add_right hl 1))

namespace Lens

variable (h : Lens M E k U L A) (h' : Lens N H l V R B) (he : Shared M E N H)

include h h' he

theorem tied (t : U1) :
    Tied (t.value L A - t.value R B) :=
  tied_of_extensions (h.traces.continuous t (admits_nil ..))
    (h'.traces.continuous t (admits_nil ..)) (fun x hx hu => he x hx hu t)
    (fun _ hx hu => ⟨h.realized.value (h.zone _ hx hu) t,
      h'.realized.value (h'.zone _ hx hu) t⟩)

theorem tied_angle (t : U1) {i : Slot} (hi : Horizontal i) :
    Tied (D (axis i) (t.value L A - t.value R B)) := by
  have hw : 0 ∉ [i] := by rcases hi with rfl|rfl <;> decide
  have hk : Admits true k [i] := ⟨h.level,fun _ => hw⟩
  have hl : Admits true l [i] := ⟨h'.level,fun _ => hw⟩
  have hp := h.traces.continuous t hk
  have hq := h'.traces.continuous t hl
  apply (hp.sub hq).congr
  intro x hx
  rw [Pi.sub_apply]
  by_cases hz : x 0 = 0
  · rw [closedValue,ite_eq_left hz,he.all h.traces h'.traces hk hl x hx hz t,sub_self]
  have ha := h.zone _ hx hz
  have hb := h'.zone _ hx hz
  rw [closedValue,ite_eq_right hz,h.realized.angle ha t h.level hi,
    h'.realized.angle hb t h'.level hi]
  exact D_sub _ (((h.realized.point ha).observed t).target.differentiableAt
    (by have := h.level; simp; omega)) (((h'.realized.point hb).observed t).target.differentiableAt
    (by have := h'.level; simp; omega))

theorem common : Face.Common ⟨L,R,A,B⟩ :=
  ⟨h.tied h' he,fun _ hi => h.tied_angle h' he .trace hi,
    fun _ hi => h.tied_angle h' he .shear hi⟩

end Lens

end Vacuum.Cap
