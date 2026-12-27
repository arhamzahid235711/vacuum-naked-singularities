module

public import Vacuum.Repair.VariableSpeed

/-!
# Uniform Sobolev budgets for smooth gluing under normalized translations
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory Wave
namespace LocalWave

variable {ι : Type} [Fintype ι] {m : ℕ} {U V : Wave.Field ι} {M R : ℝ}

def Budget (m : ℕ) (M : ℝ) (U : Wave.Field ι) :=
  ∀ i (w : Word), w.length ≤ m → L2Bound M (jet w (U i))

lemma budget_cost (ι : Type) [Fintype ι] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ M, 0 ≤ M → ∀ U : Wave.Field ι, Budget m M U → size m U ≤ C*M := by
  let A := ∑ _w ∈ words m, ∑ _i : ι, (1:ℝ)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  refine ⟨1+Real.sqrt A,by positivity,fun M hm U hu => ?_⟩
  apply le_trans (b:=Real.sqrt A * M) _ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hm)
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq,mul_pow,Real.sq_sqrt hA]
  unfold A
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [one_mul]
  exact (hu i w (mem_words.mp hw)).bound

omit [Fintype ι] in
lemma budget_zero (m : ℕ) : Budget m 0 (0 : Wave.Field ι) := by
  intro i w hw
  rw [Pi.zero_apply,jet_zero]
  exact L2Bound.zero

lemma budget_of_slice (h : Slice R U) (he : size m U ≤ M) : Budget m M U :=
  fun i w hw => (h.l2 w hw i).mono he

lemma l2_product {f g : Scalar} {J : ℝ} (w : Word)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ v : Word, v.length ≤ w.length → ∀ x, |jet v f x| ≤ J)
    (hl : ∀ v : Word, v.length ≤ w.length → L2Bound M (jet v g)) :
    L2Bound (2^w.length * J * M) (jet w (f*g)) := by
  induction w using List.reverseRecOn generalizing f g with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact (hl [] le_rfl).mul_left hf (hp [] le_rfl)
  | append_singleton w i ih =>
    have h₁ := ih (f:=diff i f) (jet_smooth hf [i]) hg
      (fun v hv => by
        have ht := hp (v++[i]) (by simp; omega)
        rw [jet_append] at ht
        exact ht)
      (fun v hv => hl v (by simp; omega))
    have h₂ := ih hf (g:=diff i g) (jet_smooth hg [i])
      (fun v hv => hp v (by simp; omega))
      (fun v hv => by
        have ht := hl (v++[i]) (by simp; omega)
        rw [jet_append] at ht
        exact ht)
    have he : jet (w++[i]) (f*g) = jet w (diff i f*g) + jet w (f*diff i g) :=
      funext fun _ => jet_mul_last_at (contDiff_infty.mp hf (w.length+1)).contDiffAt
        (contDiff_infty.mp hg (w.length+1)).contDiffAt w i le_rfl
    rw [he,List.length_append,List.length_singleton,pow_succ]
    convert h₁.add h₂ using 1
    ring

def spot (a : Space) := Wave.move (-a) (gate (1/2))

def paste (a : Space) (U V : Wave.Field ι) : Wave.Field ι :=
  fun i => V i + spot a * (Wave.move (-a) (U i) - V i)

lemma spot_smooth (a : Space) : ContDiff ℝ ∞ (spot a) :=
  move_smooth (gate_smooth _) _

lemma spot_inside {a x : Space} (h : ‖x-a‖ < 1/2) : spot a x = 1 :=
  gate_inside (by norm_num) h.le

lemma spot_outside {a x : Space} (h : 1 ≤ ‖x-a‖) : spot a x = 0 :=
  gate_outside (by norm_num) (by change 5/4*(1/2) ≤ ‖x-a‖; linarith)

lemma spot_bound (a : Space) (w : Word) (hw : w.length ≤ m) (x : Space) :
    |jet w (spot a) x| ≤ jetPeak (gate (1/2)) m := by
  rw [spot,move_jet (gate_smooth _)]
  exact jetPeak_bound (contDiff_infty.mp (gate_smooth _) m)
    (gate_compact (by norm_num : (0:ℝ)<1/2)) w hw _

end LocalWave
end Vacuum.Repair
