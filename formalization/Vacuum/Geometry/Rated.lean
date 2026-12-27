module

public import Vacuum.Geometry.AngularProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Uniform conormal estimates on any specified class of samples.
The constant is independent of the sample. In particular a compact
angular tile and a finite commutation order can be held fixed
before taking all possible tilted reference functions.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Complex Filter
open scoped Topology ComplexConjugate

variable {Q : Type*} {k n : ℕ} {loc : Q → Vec} {K : Set Vec}
   {f g : Q → Scalar} {a b c d : Q → ℝ}

structure Rated (loc : Q → Vec) (k : ℕ) (f : Q → Scalar) (a : Q → ℝ) : Prop where
  regular : ∀ q, ContDiffAt ℝ k (f q) (loc q)
  nonneg : ∀ q, 0 ≤ a q
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, sumSq k (f q) (loc q) ≤ C * a q

namespace Rated

theorem self (h : ∀ q, ContDiffAt ℝ k (f q) (loc q)) :
    Rated loc k f (fun q => sumSq k (f q) (loc q)) :=
  ⟨h,fun _ => sumSq_nonneg ..,1,zero_le_one,fun _ => (one_mul _).symm.le⟩

theorem factor_le (h : Rated loc k f a) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ q, 0 ≤ b q)
    (hle : ∀ q, a q ≤ D * b q) : Rated loc k f b := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨h.regular,hb,C*D,mul_nonneg hC hD,fun q => ?_⟩
  rw [mul_assoc]
  exact (hc q).trans (mul_le_mul_of_nonneg_left (hle q) hC)

theorem mono (h : Rated loc k f a) (hle : ∀ q, a q ≤ b q) : Rated loc k f b :=
  h.factor_le zero_le_one (fun q => (h.nonneg q).trans (hle q))
    (fun q => by rw [one_mul]; exact hle q)

theorem congr (h : Rated loc k f a) (he : ∀ q, f q =ᶠ[𝓝 (loc q)] g q) :
    Rated loc k g a := by
  obtain ⟨C,hC,hc⟩ := h.bound
  exact ⟨fun q => (h.regular q).congr_of_eventuallyEq (he q).symm,h.nonneg,C,hC,
    fun q => (sumSq_congr (he q).symm k).trans_le (hc q)⟩

theorem eq (h : Rated loc k f a) (he : ∀ q x, f q x = g q x) : Rated loc k g a :=
  h.congr fun q => Eventually.of_forall (he q)

theorem add (h : Rated loc k f a) (h' : Rated loc k g a) :
    Rated loc k (fun q x => f q x + g q x) a := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨fun q => (h.regular q).add (h'.regular q),h.nonneg,2*C+2*D,by positivity,fun q => ?_⟩
  apply (sumSq_add (h.regular _) (h'.regular _)).trans
  linarith only [hc q,hd q]

theorem scale (h : Rated loc k f a) (z : ℂ) : Rated loc k (fun q x => z * f q x) a := by
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨fun q => contDiffAt_const.mul (h.regular q),h.nonneg,normSq z*C,
    mul_nonneg (normSq_nonneg _) hC,fun q => ?_⟩
  rw [sumSq_const z (h.regular q),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc q) (normSq_nonneg _)

theorem neg (h : Rated loc k f a) : Rated loc k (fun q x => -f q x) a :=
  (h.scale (-1)).eq fun _ _ => neg_one_mul _

theorem sub (h : Rated loc k f a) (h' : Rated loc k g a) :
    Rated loc k (fun q x => f q x - g q x) a :=
  (h.add h'.neg).eq fun _ _ => (sub_eq_add_neg ..).symm

theorem cnj (h : Rated loc k f a) : Rated loc k (fun q x => conj (f q x)) a := by
  obtain ⟨C,hC,hc⟩ := h.bound
  exact ⟨fun q => conjCLE.contDiff.contDiffAt.comp _ (h.regular q),h.nonneg,C,hC,
    fun q => (sumSq_cnj (h.regular q)).trans_le (hc q)⟩

theorem mul (h : Rated loc k f a) (h' : Rated loc k g b) :
    Rated loc k (fun q x => f q x * g q x) (fun q => a q * b q) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := h'.bound
  refine ⟨fun q => (h.regular q).mul (h'.regular q),fun q => mul_nonneg (h.nonneg _) (h'.nonneg _),
    productConstant k*(C*D),mul_nonneg (productConstant_nonneg _) (by positivity),fun q => ?_⟩
  apply (sumSq_rough (h.regular q) (h'.regular q)).trans
  rw [mul_assoc,mul_mul_mul_comm C D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hc q) (hd q)
    (sumSq_nonneg ..) (mul_nonneg hC (h.nonneg q))) (productConstant_nonneg _)

theorem fixed (k : ℕ) {p : Scalar} (hp : coeff p) (hc : IsCompact K)
    (hk : K ⊆ patch) (he : ∀ q, loc q ∈ K) : Rated loc k (fun _ => p) (fun _ => 1) := by
  obtain ⟨A,hA,ha⟩ := hp.bounded k hc hk
  exact ⟨fun q => (hp _ (hk (he q))).of_le (by simp),fun _ => zero_le_one,A,hA,
    fun q => by rw [mul_one]; exact ha _ (he q)⟩

theorem smooth (h : Rated loc k f a) {p : Scalar} (hp : coeff p)
    (hc : IsCompact K) (hk : K ⊆ patch) (he : ∀ q, loc q ∈ K) :
    Rated loc k (fun q x => p x * f q x) a :=
  ((fixed k hp hc hk he).mul h).mono fun _ => (one_mul _).le

end Rated
end Vacuum.Geometry.Spin.Spherical.Calc
