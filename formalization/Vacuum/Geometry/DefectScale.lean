module

public import Vacuum.Geometry.FilteredEnergy

/-!
The terms allowed in the principal commutator at order n. They have
one frame defect and one curvature component. Each factor has at
most n conormal derivatives and their combined order is at most n+1.
The frame defect is measured in the conormal basis.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc.Defect

open Filter
open scoped Topology

abbrev Drift := Slot → Slot → Vec → ℝ
abbrev Data := Drift × (Vec → Pack)

def drift (b : Drift) (i : Slot) (x : Vec) := ∑ j, b i j x • conormal j x

def velocities : Inputs Drift (Slot × Slot) :=
  ⟨fun ij b x => ↑(b ij.1 ij.2 x),fun _ => 0⟩

def test (n : ℕ) (q : Data) (x : Vec) :=
  (∀ i j, ContDiffAt ℝ n (q.1 i j) x) ∧ ContDiffAt ℝ (↑(n+1:ℕ)) q.2 x

def term (i : Slot × Slot) (r : Fin 5) (I J : List Slot) (q : Data) (x : Vec) :=
  iter I (velocities.field i q.1) x * iter J (packInputs.field r q.2) x

def terms (n h : ℕ) (f : Family Data) : Prop :=
  ∃ i r I J, I.length ≤ n ∧ J.length ≤ n ∧ I.length+J.length ≤ n+1 ∧
    f = weight (h-r.val) (term i r I J)

variable {n k : ℕ} {q : Data} {x : Vec}

theorem test.front (h : test n q x) : velocities.regular n q.1 x :=
  fun i => Complex.ofRealCLM.contDiff.contDiffAt.comp x (h.1 i.1 i.2)

theorem test.curvature (h : test n q x) : packInputs.regular (n+1) q.2 x :=
  contDiffAt_pi.mp h.2

theorem test.weaken (h : test n q x) (hk : k ≤ n) : test k q x :=
  ⟨fun i j => (h.1 i j).of_le (Nat.cast_le.mpr hk),
    h.2.of_le (Nat.cast_le.mpr (by omega))⟩

theorem test.near (h : test n q x) : ∀ᶠ y in 𝓝 x, test n q y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ n (q.1 i j) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.1 i j).eventually (Inputs.finite _)
  exact he.and (h.2.eventually (Inputs.finite _))

theorem term_diff {I J : List Slot} (hI : I.length ≤ n) (hJ : J.length ≤ n)
    (i : Slot × Slot) (r : Fin 5) : DiffOn (test (n+1)) (term i r I J) := by
  intro q x _ hp
  exact (iter_diff I (hp.front i) (by omega)).fun_mul
    (iter_diff J (hp.curvature r) (by omega))

theorem derivative (n h : ℕ) (f : Family Data) (hf : terms n h f) (a : Slot) :
    Span (test (n+1)) (terms (n+1) h) (fun q => du a (f q)) := by
  obtain ⟨i,r,I,J,hI,hJ,hs,rfl⟩ := hf
  let k := h-r.val
  let P := terms (n+1) h
  have ha : P (weight k (term i r I J)) := ⟨i,r,I,J,by omega,by omega,by omega,rfl⟩
  have hb : P (weight k (term i r (a::I) J)) :=
    ⟨i,r,a::I,J,by simp [hI],by omega,by simp; omega,rfl⟩
  have hc : P (weight k (term i r I (a::J))) :=
    ⟨i,r,I,a::J,by omega,by simp [hJ],by simp; omega,rfl⟩
  apply ((Span.basic ha).const_mul (if a=0 then (k:ℂ) else 0) |>.add
    ((Span.basic hb).add (Span.basic hc))).eq
  intro q x hx hp
  rw [du_weight hx (term_diff hI hJ i r q x hx hp)]
  simp only [weight,du,k]
  unfold term
  rw [D_product (iter_diff I (hp.front i) (by omega))
    (iter_diff J (hp.curvature r) (by omega)),mul_add]
  rfl

def scale : Scale Data where
  test := test
  atoms := terms
  covers n _ _ _ h := (h.weaken (Nat.le_succ n)).near
  regular := by
    rintro n h _ ⟨i,r,I,J,hI,hJ,_,rfl⟩
    exact (term_diff hI hJ i r).weighted _
  persist := by
    rintro n h _ ⟨i,r,I,J,hI,hJ,hs,rfl⟩
    exact Span.basic ⟨i,r,I,J,by omega,by omega,by omega,rfl⟩
  step := derivative
  lower := by
    rintro n h _ ⟨i,r,I,J,hI,hJ,hs,rfl⟩
    apply Span.more_weight (k:=h-r.val) _ (by omega)
    exact Span.basic ⟨i,r,I,J,hI,hJ,hs,rfl⟩
  raise := by
    rintro n h _ ⟨i,r,I,J,hI,hJ,hs,rfl⟩
    have ha : terms n (h+1) (weight (h+1-r.val) (term i r I J)) :=
      ⟨i,r,I,J,hI,hJ,hs,rfl⟩
    apply Span.congr (Span.more_weight (Span.basic ha) (l:=h-r.val+1) (by omega))
    exact fun q x => (weight_succ _ _ q x).symm

/-- A velocity differentiated at most once may multiply any controlled
curvature factor of order n+1 in a first commutation. -/
theorem multiply {f : Family Drift} {g : Family (Vec → Pack)} {h : ℕ}
    (hf : Level velocities.scale 1 0 f)
    (hg : Level packInputs.scale (n+1) h g) :
    Level scale (n+1) h (fun q x => f q.1 x * g q.2 x) := by
  have h₁ : Span (test (n+1))
      (fun b => ∃ z, velocities.basic 1 0 z ∧ b = fun q => z q.1) (fun q => f q.1) := by
    apply Span.bind hf Prod.fst
    · intro q x _ hp i
      exact (hp.front i).of_le (by simp)
    · exact fun z hz => Span.basic ⟨z,hz,rfl⟩
  have h₂ : Span (test (n+1))
      (fun b => ∃ z, packInputs.basic (n+1) h z ∧ b = fun q => z q.2) (fun q => g q.2) := by
    apply Span.bind hg Prod.snd
    · intro q x _ hp i
      exact (hp.curvature i).of_le (Nat.cast_le.mpr (Nat.le_succ _))
    · exact fun z hz => Span.basic ⟨z,hz,rfl⟩
  apply h₁.product h₂
  rintro _ _ ⟨_,⟨i,I,hI,rfl⟩,rfl⟩ ⟨_,⟨r,J,hJ,rfl⟩,rfl⟩
  apply Span.basic
  refine ⟨i,r,I,J,by omega,hJ,by omega,?_⟩
  funext q x
  simp only [weight,velocities,packInputs,term,Nat.sub_zero,pow_zero,one_mul]
  ring

end Vacuum.Geometry.Spin.Spherical.Calc.Defect
