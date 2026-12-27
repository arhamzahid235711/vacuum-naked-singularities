module

public import Vacuum.Repair.Newton

/-!
# Centred dyadic series for the Newton potential and its Laplacian

The arbitrary scale s can be taken as the local radius or the distance
between two points. Both series telescope before passage to the limit.
-/
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real
namespace Vacuum.Repair

lemma jet_add_smooth {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : Word) : jet w (f+g) = jet w f + jet w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons, ih, diff_add ((jet_smooth hf w).differentiable (by simp))
      ((jet_smooth hg w).differentiable (by simp))]
    rfl

lemma lap_add_smooth {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f+g) = lap f + lap g := by
  funext x
  change (∑ i, jet [i,i] (f+g) x) = _
  simp only [jet_add_smooth hf hg, Pi.add_apply, Finset.sum_add_distrib]
  rfl

namespace Newton

def large (s : ℝ) (n : ℕ) := s * 2^n
def small (s : ℝ) (n : ℕ) := s * (2⁻¹)^n

variable {s t : ℝ} {f : Scalar}

theorem large_pos (hs : 0 < s) (n : ℕ) : 0 < large s n := by unfold large; positivity
theorem small_pos (hs : 0 < s) (n : ℕ) : 0 < small s n := by unfold small; positivity

lemma large_succ (s : ℝ) (n : ℕ) : 2 * large s n = large s (n+1) := by
  unfold large
  rw [pow_succ]
  ring

lemma small_succ (s : ℝ) (n : ℕ) : 2 * small s (n+1) = small s n := by
  unfold small
  rw [pow_succ]
  ring

lemma large_tendsto (hs : 0 < s) : Tendsto (large s) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hs

lemma small_tendsto (s : ℝ) : Tendsto (small s) atTop (𝓝 0) := by
  unfold small
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).const_mul s

lemma telescope (s : ℝ) (u : ℝ → ℝ) (v : ℕ → ℝ)
    (h : ∀ n, v n = (u (large s n) - u (large s (n+1))) +
      (u (small s (n+1)) - u (small s n))) (N : ℕ) :
    (∑ n ∈ Finset.range N, v n) = u (small s N) - u (large s N) := by
  induction N with
  | zero => simp [large, small]
  | succ N ih => rw [Finset.sum_range_succ, ih, h]; ring

def piece (s : ℝ) (f : Scalar) (n : ℕ) : Scalar :=
  conv (shell (large s n)) f + conv (shell (small s (n+1))) f

theorem single_smooth (ht : 0 < t) (hf : Continuous f) :
    ContDiff ℝ ∞ (conv (shell t) f) :=
  conv_smooth (shell_smooth _) (shell_compact ht) hf

theorem piece_smooth (hs : 0 < s) (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (piece s f n) :=
  (single_smooth (large_pos hs _) hf).add (single_smooth (small_pos hs _) hf)

theorem piece_jet (hs : 0 < s) (hf : Continuous f) (n : ℕ) (w : Word) (x : Space) :
    jet w (piece s f n) x =
      jet w (conv (shell (large s n)) f) x +
      jet w (conv (shell (small s (n+1))) f) x := by
  rw [piece, jet_add_smooth (single_smooth (large_pos hs _) hf)
    (single_smooth (small_pos hs _) hf)]
  rfl

theorem single_value (t : ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    conv (shell t) f x = conv (trunc t) f x - conv (trunc (2*t)) f x := by
  rw [shell, conv_sub_left (trunc_smooth _).continuous (trunc_smooth _).continuous hf hc]
  rfl

theorem single_lap (ht : 0 < t) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    lap (conv (shell t) f) x = conv (mass t) f x - conv (mass (2*t)) f x := by
  rw [lap_conv (shell_smooth _) (shell_compact ht) hf, lap_shell,
    conv_sub_left (mass_smooth _).continuous (mass_smooth _).continuous hf hc]
  rfl

theorem piece_sum (s : ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) (N : ℕ) :
    (∑ n ∈ Finset.range N, piece s f n x) =
      conv (trunc (small s N)) f x - conv (trunc (large s N)) f x := by
  refine telescope s (fun t => conv (trunc t) f x) _ (fun n => ?_) _
  rw [piece, Pi.add_apply, single_value _ hf hc, single_value _ hf hc, large_succ, small_succ]

theorem lap_piece_sum (hs : 0 < s) (hf : Continuous f) (hc : HasCompactSupport f)
    (x : Space) (N : ℕ) :
    (∑ n ∈ Finset.range N, lap (piece s f n) x) =
      conv (mass (small s N)) f x - conv (mass (large s N)) f x := by
  refine telescope s (fun t => conv (mass t) f x) _ (fun n => ?_) _
  rw [piece, lap_add_smooth (single_smooth (large_pos hs _) hf)
    (single_smooth (small_pos hs _) hf), Pi.add_apply, single_lap (large_pos hs _) hf hc,
    single_lap (small_pos hs _) hf hc, large_succ, small_succ]

theorem potential_limit (hs : 0 < s) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, piece s f n x) atTop (𝓝 (potential f x)) := by
  simp_rw [piece_sum s hf hc]
  simpa only [sub_zero] using (trunc_small hf hc x (small_pos hs) (small_tendsto _)).sub
    (trunc_large hf hc x (large_pos hs) (large_tendsto hs))

theorem lap_limit (hs : 0 < s) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, lap (piece s f n) x) atTop (𝓝 (f x)) := by
  simp_rw [lap_piece_sum hs hf hc]
  simpa only [sub_zero] using (mass_small hf hc x (small_pos hs) (small_tendsto _)).sub
    (mass_large hf hc x (large_pos hs) (large_tendsto hs))

end Newton
end Vacuum.Repair
