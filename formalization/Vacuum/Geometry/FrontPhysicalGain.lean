module

public import Vacuum.Geometry.FrontPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The geometric iteration for the three outgoing equations on the
actual chain of dilated annuli. Neither the source constants nor the
output constants depend on the number of scales or the core radius. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round.Front

open Calc Shell Set

inductive Channel
  | trace
  | shear
  | compensated

namespace Channel

def power : Channel → ℕ
  | trace => 1
  | shear => 1
  | compensated => 2

def weight : Channel → ℕ
  | trace => 0
  | shear => 2
  | compensated => 1

variable {n N : ℕ} {q r : Piece n} {A B C : ℝ}

def field (t : Channel) (q : Piece n) : Scalar :=
  match t with
  | trace => expansion q.M q.E
  | shear => Front.shear q.M q.E
  | compensated => gradient q.M q.E

theorem shared (t : Channel) (h : ∀ v ∈ doubled, Atlas q.M r.M q.E r.E n 0 v) :
    Shared t.weight (t.field q) (t.field r) := by
  obtain ⟨ha,hb,hc⟩ := shared_fields h
  cases t
  · exact ha
  · exact hb
  exact hc

theorem seam (t : Channel) (h : Linked q r) :
    Seam t.power (t.field q) (t.field r) := by
  cases t
  · exact h.expansion_seam
  · exact h.shear_seam
  exact h.gradient_seam

theorem paid (hn : 6 ≤ n) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : Channel, ∀ q : Piece n, ∀ {A}, q.A ≤ A →
      FrameBand q.E (C*q.B) →
      Step n t.power (C*q.B) ((1+D)*(A+q.B^3)) q.E (t.field q) := by
  obtain ⟨D,hD,hd⟩ := Piece.complete hn hC
  refine ⟨D,hD,?_⟩
  intro t q A hA he
  have hy : Step n t.power (C*q.B) (D*q.new) q.E (t.field q) := by
    obtain ⟨ha,hb,hc⟩ := hd q he
    cases t
    · exact ha
    · exact hb
    exact hc
  exact ⟨hy.frame,hy.high,hy.smooth,
    hy.source.trans (mul_le_mul (by linarith)
      (add_le_add_left hA _) (q.posA.trans q.new_ge) (by positivity))⟩

end Channel

variable {n N : ℕ} {q r : Piece n} {A B : ℝ} {Q R : ℕ → Piece n}

structure Aligned (q r : Piece n) : Prop where
  lower : q.a = r.a
  upper : q.b = r.b
  input : q.e = r.e
  shared : ∀ v ∈ doubled, Atlas q.M r.M q.E r.E n 0 v
  opposite : ∀ v ∈ doubled, Atlas r.M q.M r.E q.E n 0 v

theorem Aligned.reverse (h : Aligned q r) : Aligned r q :=
  ⟨h.lower.symm,h.upper.symm,h.input.symm,h.opposite,h.shared⟩

theorem Aligned.crosses (h : Aligned q r) : Crosses q.E r.E :=
  crosses_of_joined fun v hv => (h.shared v hv).transition

theorem frame_price (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q r : Piece n}, Aligned q r → q.B = r.B →
      FrameBand q.E (C*q.B) := by
  obtain ⟨C,hC,hc⟩ := frames hn
  refine ⟨C,hC,?_⟩
  intro q r h hB
  apply hc q.pos q.band.strict q.band.zero q.gauge _ h.crosses (N := r.M)
  rw [h.lower,h.upper,h.input,hB]
  exact r.gauge

structure PhysicalChain (Q R : ℕ → Piece n) (N : ℕ) (A B : ℝ) : Prop where
  common : ∀ i ≤ N, (Q i).B = B ∧ (R i).B = B
  flux : ∀ i ≤ N, (Q i).A ≤ A ∧ (R i).A ≤ A
  sphere : ∀ i ≤ N, Aligned (Q i) (R i)
  link : ∀ i < N, Linked (Q i) (Q (i+1))
  launch : ∀ t : Channel, slice 0 1 (sumSq n (t.field (Q 0))) ≤ A ∧
    slice 0 1 (sumSq n (t.field (R 0))) ≤ A

theorem paid_chain (hn : 6 ≤ n) :
    ∃ C D : ℝ, 0 ≤ D ∧ ∀ {N A B} {Q R : ℕ → Piece n}, PhysicalChain Q R N A B →
      ∀ t : Channel, Steps n t.power t.weight N (C*B) ((1+D)*(A+B^3))
        (fun i => (Q i).E) (fun i => (R i).E)
        (fun i => t.field (Q i)) (fun i => t.field (R i)) := by
  obtain ⟨C,hC,hc⟩ := frame_price (n:=n) (by omega)
  obtain ⟨D,hD,hd⟩ := Channel.paid hn hC
  refine ⟨C,D,hD,?_⟩
  intro N A B Q R h t
  have hB := (Q 0).pos.trans_eq (h.common 0 (Nat.zero_le _)).1
  have hA := (Q 0).posA.trans (h.flux 0 (Nat.zero_le _)).1
  have hl : A ≤ (1+D)*(A+B^3) := by
    rw [add_mul,one_mul]
    have : 0 ≤ D*(A+B^3) := by positivity
    linarith [show 0 ≤ B^3 by positivity]
  refine ⟨mul_nonneg hC hB,hA.trans hl,?_,?_,fun i hi => (h.sphere i hi).crosses,
    fun i hi => t.shared (h.sphere i hi).shared,
    fun i hi => t.seam (h.link i hi),(h.launch t).1.trans hl,(h.launch t).2.trans hl⟩
  · intro i hi
    obtain ⟨hl,hr⟩ := h.common i hi
    rw [← hl]
    exact hd _ _ (h.flux i hi).1 (hc (h.sphere i hi) (hl.trans hr.symm))
  intro i hi
  obtain ⟨hl,hr⟩ := h.common i hi
  rw [← hr]
  exact hd _ _ (h.flux i hi).2 (hc (h.sphere i hi).reverse (hr.trans hl.symm))

def Recovered (n : ℕ) (F : Scalar) (P : ℝ) : Prop :=
  (∀ v ∈ doubled, slice 0 v (cutSq n F) ≤ P) ∧ amount n F ≤ P

theorem physical_recovery (hn : 6 ≤ n) (t : Channel) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N A B} {Q R : ℕ → Piece n}, PhysicalChain Q R N A B →
      ∀ i ≤ N, Recovered n (t.field (Q i)) (C*(A+B^3)) := by
  obtain ⟨E,D,hD,hd⟩ := paid_chain hn
  obtain ⟨C,hC,hc⟩ := dyadic_recovery n t.power t.weight
  refine ⟨C*(1+D),by positivity,?_⟩
  intro N A B Q R h i hi
  rw [mul_assoc]
  exact hc _ _ _ _ _ _ _ (hd h t) i hi

theorem physical_contraction (hn : 6 ≤ n) (t : Channel) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N A B} {Q R : ℕ → Piece n}, PhysicalChain Q R N A B →
      B ≤ δ → A ≤ δ*B^2 → ∀ i ≤ N, Recovered n (t.field (Q i)) (B^2/4) := by
  obtain ⟨C,hC,hc⟩ := physical_recovery hn t
  let δ := 1/(8*(1+C))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro N A B Q R h hB hA i hi
  have he : C*(A+B^3) ≤ B^2/4 := by
    have hm : A+B^3 ≤ 2*δ*B^2 := by linarith [mul_le_mul_of_nonneg_right hB (sq_nonneg B)]
    have hδ' : (8*(1+C))*δ = 1 := mul_div_cancel₀ _ (by positivity)
    calc
      _ ≤ C*(2*δ*B^2) := mul_le_mul_of_nonneg_left hm hC
      _ ≤ (1+C)*(2*δ*B^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (8*(1+C))*δ*(B^2/4) := by ring
      _ = _ := by rw [hδ',one_mul]
  obtain ⟨hv,hm⟩ := hc h i hi
  exact ⟨fun v hx => (hv v hx).trans he,hm.trans he⟩

end Vacuum.Geometry.Spin.Spherical.Round.Front
