module

public import Vacuum.Repair.Families

/-!
# Separating the two highest derivatives of a product

At any order the only derivatives requiring the top-order budget are
the two extremal terms. Their coefficients are both exactly one.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

variable {m r : ℕ} {α a b c d : ℝ} {F G : Family}

lemma one_extreme (ha : 0 < a) (hb : 0 ≤ b) (sf : SmoothFamily F) (sg : SmoothFamily G)
    (w : Word) (hf : ∀ v : Word, v.length < w.length → Uniform m α a b (prolong v F))
    (hg : Through m α a c w.length G) :
    Uniform m α a (b+c) (prolong w (F*G) - prolong w F * G) := by
  induction w using List.reverseRecOn generalizing F G with
  | nil => rw [prolong_nil, prolong_nil, sub_self]; exact Uniform.zero _ _ _ _
  | append_singleton v i ih =>
    have hs : v.length < (v ++ [i]).length := by simp
    have hi : ∀ u : Word, u.length < v.length → Uniform m α a b (prolong u (prolong [i] F)) := by
      intro u hu
      rw [← prolong_append]
      exact hf _ (by simp; omega)
    have hf' : Through m α a b v.length F := fun u hu => hf u (hu.trans_lt hs)
    rw [prolong_mul sf sg, prolong_append, add_sub_right_comm]
    exact (ih (sf.prolonged [i]) sg hi (hg.lower hs.le)).add
      ((hf'.product ha hb sf (sg.prolonged [i]) (hg.diff hs i)) v le_rfl)

structure Lower (m : ℕ) (α a d b : ℝ) (r : ℕ) (F : Family) : Prop where
  smooth : SmoothFamily F
  base : Uniform m α a b F
  lower : ∀ v : Word, 0 < v.length → v.length < r → Uniform m α a (d+b) (prolong v F)

namespace Lower

lemma through (ha : 0 < a) (hd : 0 ≤ d) (hf : Lower m α a d b r F) {s : ℕ} (hs : s < r) :
    Through m α a b s F := by
  intro v hv
  by_cases he : v = []
  · subst v
    exact hf.base
  exact (hf.lower v (List.length_pos_of_ne_nil he) (hv.trans_lt hs)).weaken ha hd

lemma differentiated (hf : Lower m α a d b r F) {s : ℕ} (hs : s+1 < r) (i : Index) :
    Through m α a (d+b) s (prolong [i] F) := by
  intro v hv
  rw [← prolong_append]
  exact hf.lower _ (by simp) (by simp; omega)

lemma shift (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hf : Lower m α a d b r F) (hg : Lower m α a d c r G) {v : Word}
    (hv : v.length+1 < r) (i : Index) :
    Uniform m α a (d + (b+c)) (prolong v (prolong [i] F * G)) := by
  rw [← add_assoc]
  exact ((hf.differentiated hv i).product ha (by positivity) (hf.smooth.prolonged _) hg.smooth
    (hg.through ha hd (show v.length < r by omega))) v le_rfl

lemma mul (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : Lower m α a d b r F) (hg : Lower m α a d c r G) :
    Lower m α a d (b+c) r (F*G) := by
  refine ⟨hf.smooth.mul hg.smooth, hf.base.mul ha hb hg.base, ?_⟩
  intro w h₁ h₂
  cases w using List.reverseRecOn with
  | nil => simp at h₁
  | append_singleton v i =>
    have hv : v.length+1 < r := by simpa using h₂
    rw [prolong_mul hf.smooth hg.smooth, mul_comm F]
    have h := hg.shift ha hd hc hf hv i
    rw [add_comm c b] at h
    exact (hf.shift ha hd hb hg hv i).add h

lemma reduced (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hf : Lower m α a d b r F) (hg : Lower m α a d c r G) (v : Word)
    (hv : v.length < r) (i : Index) :
    Uniform m α a (d + (b+c))
      (prolong v (prolong [i] F * G) - prolong v (prolong [i] F) * G) := by
  rw [← add_assoc]
  apply one_extreme ha (by positivity) (hf.smooth.prolonged [i]) hg.smooth v _
    (hg.through ha hd hv)
  intro u hu
  rw [← prolong_append]
  exact hf.lower _ (by simp) (by simp; omega)

lemma mixed (ha : 0 < a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : Lower m α a d b r F) (hg : Lower m α a d c r G)
    (w : Word) (h₁ : 0 < w.length) (h₂ : w.length = r) :
    Uniform m α a (d + (b+c))
      (prolong w (F*G) - (prolong w F * G + prolong w G * F)) := by
  cases w using List.reverseRecOn with
  | nil => simp at h₁
  | append_singleton v i =>
    have hv : v.length < r := by simp at h₂; omega
    have h := hg.reduced ha hd hc hf v hv i
    rw [add_comm c b] at h
    rw [prolong_mul hf.smooth hg.smooth, mul_comm F, prolong_append, prolong_append,
      add_sub_add_comm]
    exact (hf.reduced ha hd hb hg v hv i).add h

end Lower
end Vacuum.Repair
