module

public import Vacuum.Fixed.Schur
public import Vacuum.Fixed.HodgeInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted scalar estimates from finite moment bounds

Use the actual even coefficients, including the mean. Weak closure
of the norm ball is proved by testing arbitrary finite sets of
output moments.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Vacuum.Fixed.Zonal

def weighted (k : ℕ) (f : ℝ → ℝ) (i : ℕ) := freq i ^ k * moment f (2*i)

structure Estimate (k : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn f heights
  invariant : Invariant f
  coeff : ∃ x, Represents k x f ∧ ‖x‖ ≤ a

namespace Estimate
variable {k m : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

theorem nonneg (h : Estimate k f a) : 0 ≤ a := by
  obtain ⟨_,_,hx⟩ := h.coeff
  exact (norm_nonneg _).trans hx

theorem mono (h : Estimate k f a) (he : a ≤ b) : Estimate k f b := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  exact ⟨h.cont,h.invariant,x,hx,ha.trans he⟩

theorem congr (h : Estimate k f a) (he : EqOn f g heights) : Estimate k g a := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  refine ⟨h.cont.congr he.symm,?_,x,?_,ha⟩
  · intro t ht
    rw [← he (show -t ∈ heights from abs_le.mp (by rwa [abs_neg])),
      ← he (abs_le.mp ht),h.invariant t ht]
  intro i
  rw [hx]
  exact pair_congr he (fun _ _ => rfl)

theorem add (h : Estimate k f a) (u : Estimate k g b) :
    Estimate k (fun t => f t + g t) (a+b) := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  obtain ⟨y,hy,hb⟩ := u.coeff
  refine ⟨h.cont.fun_add u.cont,?_,x+y,?_,(norm_add_le _ _).trans (add_le_add ha hb)⟩
  · intro t ht
    dsimp only
    rw [h.invariant t ht,u.invariant t ht]
  intro i
  rw [map_add,moment_add h.cont u.cont,← hx i,← hy i]
  rfl

theorem scale (h : Estimate k f a) (c : ℝ) : Estimate k (fun t => c*f t) (|c| * a) := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  refine ⟨h.cont.const_mul _,?_,c • x,?_,?_⟩
  · intro t ht; dsimp only; rw [h.invariant t ht]
  · intro i
    rw [map_smul,moment_scale,← hx i]
    rfl
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem partial_bound (h : Estimate k f a) (L : Finset ℕ) :
    ∑ i ∈ L, weighted k f i ^ 2 ≤ a^2 := by
  obtain ⟨x,hx,ha⟩ := h.coeff
  have he (i) : weighted k f i = x i := (hx.coordinate i).symm
  simp_rw [he]
  exact (coeff_partial _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)

theorem of_partial (hc : ContinuousOn f heights) (hi : Invariant f) (ha : 0 ≤ a)
    (hb : ∀ L : Finset ℕ, ∑ i ∈ L, weighted k f i ^ 2 ≤ a^2) :
    Estimate k f a := by
  have hu : Summable (fun i => weighted k f i ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hb
  have hw : Memℓp (weighted k f) 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hu
  let x : Coeff := ⟨_,hw⟩
  refine ⟨hc,hi,x,represents_iff.mpr (fun _ => rfl),?_⟩
  apply le_of_sq_le_sq _ ha
  rw [← (norm_sum x).tsum_eq]
  exact hu.tsum_le_of_sum_le hb

theorem lower_order (h : Estimate k f a) (hm : m ≤ k) : Estimate m f a := by
  apply of_partial h.cont h.invariant h.nonneg
  intro L
  apply le_trans _ (h.partial_bound L)
  apply Finset.sum_le_sum
  intro i _
  rw [weighted,weighted,mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos (freq_pos _) _).le
    (pow_le_pow_right₀ (one_le_freq _) hm) _) (sq_nonneg _)

theorem of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ}
    (hc : ContinuousOn f heights) (hi : Invariant f) (ha : 0 ≤ a)
    (hF : ∀ᶠ i in l, ContinuousOn (F i) heights)
    (hu : TendstoUniformlyOn F f l heights)
    (hb : ∀ᶠ i in l, ∀ L : Finset ℕ, ∑ j ∈ L, weighted k (F i) j ^ 2 ≤ a^2) :
    Estimate k f a := by
  apply of_partial hc hi ha
  intro L
  have ht (j) : Tendsto (fun i => weighted k (F i) j ^ 2) l (𝓝 (weighted k f j ^ 2)) :=
    ((moment_limit hc hF hu (2*j)).const_mul (freq j ^ k)).pow 2
  exact le_of_tendsto (tendsto_finsetSum L fun j _ => ht j) (hb.mono fun _ h => h L)

end Estimate
end Vacuum.Fixed.Zonal
