module

public import Vacuum.Repair.ScaleOverlap

/-!
# Quantitative initial-data comparison at any common outer annulus
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {m n : ℕ} {e d r α : ℝ} {A B D : Data} {s : Set Space} {x p : Space}
    {f g : Scalar}

lemma holder_difference (hf : HolderOn m α e s f) (hg : HolderOn m α d s g)
    (w : Word) (hw : w.length ≤ m) (x : Space) (hx : x ∈ s) :
    |jet w (f-g) x| ≤ e+d := by
  rw [sub_eq_add_neg,jet_add_at (g:=-g) (hf.regular x hx) (hg.regular x hx).neg w hw,jet_neg,
    Pi.neg_apply]
  simpa using (abs_add_le (jet w f x) (-jet w g x)).trans
    (add_le_add (hf.bound w hw x hx) (by simpa using hg.bound w hw x hx))

lemma sample_difference_g (r : ℝ) (p : Space) (A B : Data) (i j : Index) :
    sample (zoom r p A) (false,i,j) - sample (zoom r p B) (false,i,j) =
      move p (dilate r 1 ((A-B).met i j)) := by
  funext x
  change (A.g (point r p x) i j - eucl i j) - (B.g (point r p x) i j - eucl i j) =
    1 * (A.g (point r p x) i j - B.g (point r p x) i j)
  ring

lemma sample_difference_k (r : ℝ) (p : Space) (A B : Data) (i j : Index) :
    sample (zoom r p A) (true,i,j) - sample (zoom r p B) (true,i,j) =
      move p (dilate r r ((A-B).curv i j)) := by
  funext x
  exact (mul_sub ..).symm

lemma sample_scaled (ha : A.Smooth) (hb : B.Smooth)
    (h : ScaledPair m α e r s (A-D)) (k : ScaledPair m α d r s (B-D))
    (hx : x+p ∈ s) (hn : n ≤ m+1) :
    JetDifference n (e+d) (sample (zoom r p A)) (sample (zoom r p B)) x := by
  intro i w hw
  have hs := ha.sub hb
  rw [← jet_sub_local (sample_smooth (zoom_smooth ha ..) _).contDiffAt
    (sample_smooth (zoom_smooth hb ..) _).contDiffAt]
  rcases i with ⟨_|_,i,j⟩
  · rw [sample_difference_g,move_jet (dilate_smooth (hs.g _ _) _ _)]
    have hh := holder_difference (h.g i j) (k.g i j) w (by omega) _ hx
    rw [← dilate_sub,Data.met_sub,Data.met_sub,sub_sub_sub_cancel_right,← Data.met_sub] at hh
    exact hh
  rw [sample_difference_k,move_jet (dilate_smooth (hs.K _ _) _ _)]
  have hh := holder_difference (h.K i j) (k.K i j) w (by omega) _ hx
  rw [← dilate_sub,Data.curv_sub,Data.curv_sub,sub_sub_sub_cancel_right,← Data.curv_sub] at hh
  exact hh

variable {a b L K : ℝ}

theorem shell_gap (h : SpatialRepair (n+6) α d a L e D A)
    (k : SpatialRepair (n+6) α d b L K D B)
    (hp : ‖p‖ = 1) (ha : 4*a ≤ r) (hb : 4*b ≤ r) (hr : r < L/2) :
    GapData (n+7) (3/16) (e*(a/r)^d + K*(b/r)^d) (zoom r p A) (zoom r p B) := by
  intro x hx
  refine sample_scaled h.smooth k.smooth (h.comparison r ha hr) (k.comparison r hb hr) ?_ le_rfl
  constructor
  · have he := norm_sub_le (x+p) x
    rw [add_sub_cancel_left] at he
    linarith
  linarith [norm_add_le x p]

end Einstein
end Vacuum.Repair
