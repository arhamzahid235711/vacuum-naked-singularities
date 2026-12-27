module

public import Vacuum.Global.EnergySide

/-!
# Spacelike restart of a regular vacuum isometry

Two oriented C³ Lorentz metrics satisfy the vacuum equations on their
coordinate domains. A C³ map is a local time-oriented isometry on the
open side of a C³ level with timelike gradient, up to which the map has
a value in the target. It has a local isometric continuation through
the level, with the same centre value and derivative.

The proof uses transport, vacuum Bianchi, and a Euclidean box integral.
It does not import local hyperbolic PDE uniqueness.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Restart
open Geometry

variable {M N : Lorentz} {p U : Vec} {H T T' : Vec → Vec} {L : Vec → ℝ}

theorem spacelike (hM : Oriented M T) (hN : Oriented N T')
    (hm : M.IsVacuum) (hn : N.IsVacuum) (hp : p ∈ M.domain) (hq : H p ∈ N.domain)
    (h₁ : ContDiffAt ℝ 3 M.g p) (h₂ : ContDiffAt ℝ 3 N.g (H p))
    (hl : ContDiffAt ℝ 3 L p) (hu : M.g p U U < 0)
    (hd : ∀ v, D v L p = M.g p U v) (hH : ContDiffAt ℝ 3 H p)
    (hh : ∀ᶠ x in 𝓝 p, L p < L x → IsometryJet (orientedData M T) (orientedData N T') H x) :
    ∃ Φ, ChartIsometry M N T T' Φ p ∧ Φ p = H p ∧ fderiv ℝ Φ p = fderiv ℝ H p ∧
      (∀ᶠ x in 𝓝 p, L p < L x → Φ x = H x) := by
  have hL : transverse L U p := ⟨hl,(hd U).trans_lt hu⟩
  obtain ⟨Φ,J,hp₀,hp₁,hg,hs⟩ := gauged hL hH hM hN hp hq h₁ h₂ hh
  obtain ⟨F,hF,hf,ht,hz⟩ := adapted_frame hp h₁ hu
  let C : Comparison := ⟨M,N,Φ,J,F,U⟩
  have ha : C.Local p := ⟨hg,hF,hf⟩
  have ht' : D (column F 0 p) L p < 0 := (hd _).trans_lt ht
  have hz' (i : Fin 4) (hi : i ≠ 0) : D (column F i p) L p = 0 := (hd _).trans (hz i hi)
  have hl₁ : ContDiffAt ℝ 1 L p := hl.of_le (by norm_num)
  have hzero := (ha.dynamics hm hn).unique hl₁ hL.2 ht' hz' (Comparison.side ha hl₁ hh hs)
  have hv : fderiv ℝ Φ p = fderiv ℝ H p := (C.first_zero p hzero.self_of_nhds).trans hp₁
  have he : ∀ᶠ x in 𝓝 p, ∀ u v, M.g x u v =
      N.g (Φ x) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
    filter_upwards [hzero,hg] with x hx h u v
    rw [show fderiv ℝ Φ x = J x from C.first_zero x hx,h.iso]
  have hfreq := frequent_strict (hl.differentiableAt (by norm_num)) hL.2
  have hj := BoundaryJet.of_frequently (hM.regular hp).1 (hN.regular hq).1
    (hH.of_le (by norm_num)) ((hfreq.and_eventually hh).mono fun _ hy => hy.2 hy.1)
  have hfut : N.g (Φ p) (T' (Φ p)) (fderiv ℝ Φ p (T p)) < 0 := by
    rw [hp₀,hv]
    exact hj.future
  refine ⟨Φ,chartIsometry_of_metric hM hN hp hg.self_of_nhds.tgt hg.self_of_nhds.pos he hfut,
    hp₀,hv,hs.mono fun _ hx hx' => (hx hx').1⟩

end Vacuum.Global.Restart
