module

public import Vacuum.Geometry.RoundSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
A patch version of the elliptic gain, for use with conormal
Sobolev norms. Only compact-square unweighted Euclidean integrals
remain. We do not require patch estimates at infinity.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open scoped ComplexConjugate

def patchRotation (m : ℝ) (f : Section) := ∑ i, patch (Round.lie (basis i) m f)

variable {m n : ℕ} {f g s t r w : Section} {I : List Direction}

theorem patch_opposite (i : Fin 3) (m : ℝ) (f : Section) :
    patch (Round.lie (opposite (basis i)) m f) = patch (Round.lie (basis i) m f) := by
  have hf : ‖flip i‖ = 1 := by
    unfold flip
    split <;> simp
  have he : (fun z => ‖lie (basis i) m f z‖ ^ 2) =
      (fun z => ‖lie (opposite (basis i)) m f z‖ ^ 2) := by
    funext z
    rw [lie_opposite,norm_mul,hf,one_mul]
  rw [patch,patch,he]

theorem overlap.rotations (h : overlap m f g)
    (hf : ∀ z, ContDiffAt ℝ 2 f z) (hg : ∀ z, ContDiffAt ℝ 2 g z) :
    patchRotation m f ≤ 9/4 * rotationEnergy m f ∧
    rotationEnergy m f ≤ 4 * patchRotation m f + 4 * patchRotation m g := by
  have he (i : Fin 3) :
      patch (Round.lie (basis i) m f) ≤ 9/4 * mass (Round.lie (basis i) m f) ∧
      mass (Round.lie (basis i) m f) ≤ 4 * patch (Round.lie (basis i) m f) + 4 * patch (Round.lie (basis i) m g) := by
    have hr := h.lie (basis i) (fun z => (hf z).differentiableAt (by simp))
        (fun z => (hg z).differentiableAt (by simp))
    have hc : Continuous (Round.lie (basis i) m f) :=
      continuous_iff_continuousAt.mpr fun z =>
        (lie_regular _ _ (n:=1) (hf z)).continuousAt
    have hd : Continuous (Round.lie (opposite (basis i)) m g) :=
      continuous_iff_continuousAt.mpr fun z =>
        (lie_regular _ _ (n:=1) (hg z)).continuousAt
    obtain ⟨_,hb⟩ := hr.bounded hc hd
    have hi : finite (Round.lie (basis i) m f) := ⟨hc,density_finite hc hb⟩
    refine ⟨hi.patch_le,?_⟩
    simpa only [patch_opposite] using hr.localize hi hd
  simp only [patchRotation,rotationEnergy,Finset.mul_sum,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum fun i _ => (he i).1,Finset.sum_le_sum fun i _ => (he i).2⟩

theorem overlap.regularSphere (h : overlap m f g)
    (hf : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) f z)
    (hg : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) g z) :
    Round.regularSphere n m f ∧ Round.regularSphere n m g := by
  refine ⟨⟨hf,fun J hj => (h.words hf hg (by omega : J.length ≤ n+2)).bounded ?_ ?_⟩,
    ⟨hg,?_⟩⟩
  · exact continuous_iff_continuousAt.mpr fun z =>
      (lift_regular J _ (k:=0) (hf z) (by omega)).continuousAt
  · exact continuous_iff_continuousAt.mpr fun z =>
      (lift_regular _ _ (k:=0) (hg z) (by rw [List.length_map]; omega)).continuousAt
  have he : overlap m g f := by
    intro z hz
    have hv := h (invert z) (invert_mem hz)
    have hu : unit z * unit (invert z) = 1 := by
      have hp := complexCoord_nonzero hz
      have hc : conj (complexCoord z) ≠ 0 := by simpa using hp
      rw [unit,unit,invert_complex hz,map_inv₀]
      field_simp
    rw [invert_involutive hz] at hv
    rw [hv,← mul_assoc,← mul_pow,hu,one_pow,one_mul]
  exact he.pole (n:=n+1) (fun z => (hg z).of_le (Nat.cast_le.mpr (by omega)))
    (fun z => (hf z).of_le (Nat.cast_le.mpr (by omega)))

theorem compact_relation
    (hf : overlap 2 f g) (hs : overlap 0 s t)
    (hfr : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) f z)
    (hgr : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) g z)
    (hsr : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) s z)
    (htr : ∀ z, ContDiffAt ℝ (↑(n+2:ℕ)) t z)
    (hc : lower 2 f = raiseScalar s + r) (hd : lower 2 g = raiseScalar t + w)
    (hi : I.length ≤ n) :
    let F := lift I 2 f
    let G := lift (I.map opposite) 2 g
    let S := lift I 0 s
    let T := lift (I.map opposite) 0 t
    let R := lift I 1 r
    let W := lift (I.map opposite) 1 w
    patchRotation 2 F ≤ 36*(patchRotation 0 S + patchRotation 0 T + patch R + patch W) ∧
    patchRotation 0 S ≤ 18*(patchRotation 2 F + patchRotation 2 G + patch R + patch W) := by
  intro F G S T R W
  obtain ⟨hh,hj⟩ := hf.regularSphere hfr hgr
  obtain ⟨hk,hl⟩ := hs.regularSphere hsr htr
  norm_num at hk hl
  have ho : I.length ≤ n+2 := by omega
  have hv : (I.map opposite).length ≤ n := by simpa using hi
  have hfg : overlap 2 F G := by simpa using hf.words hfr hgr ho
  have hst : overlap 0 S T := by simpa using hs.words hsr htr ho
  have hF : ∀ z, ContDiffAt ℝ 2 F z := (hh.enough _ hi).choose_spec.regular
  have hG : ∀ z, ContDiffAt ℝ 2 G z := (hj.enough _ hv).choose_spec.regular
  have hS : ∀ z, ContDiffAt ℝ 2 S z := (hk.enough _ hi).choose_spec.regular
  have hT : ∀ z, ContDiffAt ℝ 2 T z := (hl.enough _ hv).choose_spec.regular
  have hR : lower 2 F = raiseScalar S + R := lift_relation hc hh.enough hk.enough hi
  have hW : lower 2 G = raiseScalar T + W := lift_relation hd hj.enough hl.enough hv
  have hrw : overlap 1 R W := by
    have h₁ := hfg.lower (fun z => (hF z).differentiableAt (by simp))
        (fun z => (hG z).differentiableAt (by simp))
    have h₂ := hst.raise (fun z => (hS z).differentiableAt (by simp))
        (fun z => (hT z).differentiableAt (by simp))
    rw [hR,hW] at h₁
    intro z hz
    have he := h₁ _ hz
    rw [Pi.add_apply,Pi.add_apply,h₂ _ hz,mul_add] at he
    exact add_left_cancel he
  obtain ⟨hfi,h₁,h₂⟩ := gain_relation hh hk hi hc
  have hwi := (gain_relation hj hl hv hd).1
  have hlc := hrw.localize hfi hwi.1
  have hp := hfg.rotations hF hG
  have hq := hst.rotations hS hT
  norm_num at hp hq
  change rotationEnergy 2 F ≤ 4 * (rotationEnergy 0 S + mass R) at h₁
  change rotationEnergy 0 S ≤ 2 * (rotationEnergy 2 F + mass R) at h₂
  constructor
  · linarith only [hp.1,hq.2,h₁,hlc]
  · linarith only [hq.1,hp.2,h₂,hlc]

end Vacuum.Geometry.Spin.Spherical.Round
