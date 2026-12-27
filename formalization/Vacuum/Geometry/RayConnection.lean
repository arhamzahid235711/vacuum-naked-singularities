module

public import Vacuum.Geometry.RayMixed
public import Vacuum.Geometry.CompactDivergence
public import Vacuum.Geometry.RoundTransport

/-!
Application of the high signed primitives to the actual connection
entries. The vanishing transverse acceleration and its angular and
tangential jets follow from the adapted null front. The incoming
shear is averaged on its own side; no corresponding trace is used.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Filter Set MeasureTheory
open scoped Topology

variable {M : Lorentz} {E : Tetrad} {n : ℕ} {x : Vec} {K S : Set Vec} {c : ℝ}

theorem Reserve.entry_regular (h : Reserve M E n x) (i : Entry) :
    ContDiffAt ℝ (↑(n+1:ℕ)) (connectionField M E i) x := by
  let k := n+1
  have hg : ContDiffAt ℝ (↑k+1) M.g x := by
    rw [← Nat.cast_succ]
    exact h.metric.of_le (Nat.cast_le.mpr (by unfold k; omega))
  have he (j : Slot) : ContDiffAt ℝ (↑k+1) (E j) x := by
    rw [← Nat.cast_succ]
    exact h.tetrad j
  have hr := rot_regular h.here.inside hg he
  have ha (j : Slot) : ContDiffAt ℝ k (fun y => (Spin.coeff M E y (E j y)).A) x :=
    mk_regular ((((hr j 0 1).neg.div_const 2)).div_const 2) ((hr j 2 3).neg.div_const 2)
  have hb (j : Slot) : ContDiffAt ℝ k (fun y => (Spin.coeff M E y (E j y)).B) x :=
    mk_regular ((hr j 0 2).div_const 2) ((hr j 0 3).div_const 2)
  have hc (j : Slot) : ContDiffAt ℝ k (fun y => (Spin.coeff M E y (E j y)).C) x :=
    mk_regular ((hr j 1 2).div_const 2) ((hr j 1 3).neg.div_const 2)
  have hi : ContDiffAt ℝ k (fun _ : Vec => Complex.I) x := contDiffAt_const
  have hρ : ContDiffAt ℝ k rho x := (rho_coeff x h.patch_mem).of_le (by simp)
  cases i
  · exact ha 1
  · exact hb 1
  · exact hc 1
  · exact ((ha 2).add (hi.mul (ha 3))).sub ((polar_coeff.1 x h.patch_mem).of_le (by simp))
  · exact Bm_regular h.here.inside hg he
  · exact ((hc 2).add (hi.mul (hc 3))).sub hρ
  · exact ((ha 2).sub (hi.mul (ha 3))).sub ((polar_coeff.2 x h.patch_mem).of_le (by simp))
  · exact ((hb 2).sub (hi.mul (hb 3))).add hρ
  · exact Cbar_regular h.here.inside hg he

theorem SmoothPiece.entry_domain (h : SmoothPiece M E n S) (hv : ∀ x ∈ S, x 1 ≤ 2)
    (i : Entry) : RayDomain n S (connectionField M E i) := by
  refine ⟨h.compact,fun _ hx => (h.reserve hx).patch_mem,?_,
    fun _ hx => (h.reserve hx).entry_regular i⟩
  intro x hx hn
  have hh := h.chart x hx
  exact ⟨⟨hh.scale,hv x hx⟩,div_ne_zero hn (zero_lt_one.trans_le hh.scale).ne',
    hh.width,hh.magnitude⟩

theorem incoming_entry_mixed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) (hc' : 0 < c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec}, S ⊆ K →
      SmoothPiece M E n S → (∀ x ∈ S, x 1 ≤ 2) → Reached S c →
      Attains S (sumSq n (scaledField M E .Bm))
        (A * (∫ x in S, weightedSum n (4/3) (normal (Bm M E)) x) +
          B * (∫ x in S, sumSq n (Bm M E) x)) := by
  obtain ⟨A,B,ha,hb,hh⟩ := incoming_mixed n hc hk hc'
  exact ⟨A,B,ha,hb,fun hs h hv hr => hh hs (h.entry_domain hv .Bm) hr⟩

theorem transverse_entry_mixed (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {S : Set Vec}, S ⊆ K →
      SmoothPiece M E n S → (∀ x ∈ S, x 1 ≤ 2) → Reached S 0 →
      (∀ x ∈ S, x 0 = 0 → FrontAt M E x) →
      Attains S (sumSq n (scaledField M E .CL))
        (A * (∫ x in S, weightedSum n (-(1/2)) (normal (connectionField M E .CL)) x)) := by
  obtain ⟨A,ha,hh⟩ := outgoing_mixed n hc hk
  refine ⟨A,ha,?_⟩
  intro M E S hs h hv hr hf
  apply hh hs (h.entry_domain hv .CL) hr
  intro x hx hz
  exact (hf _ hx hz).front_near.mono fun _ hy he => (hy he).C_zero

end Vacuum.Geometry.Spin.Spherical.Calc
