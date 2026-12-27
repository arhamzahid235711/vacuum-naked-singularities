module

public import Vacuum.Geometry.TangentWords

/-!
Identification of the trace controlled by the signed physical
current with the ordinary coordinate derivatives used to define
the local Hⁿ(v,ω) norm in (G9).
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Calc

open Set Filter MeasureTheory Shell Complex

theorem succ_word {I : List Slot} (h : 0 ∉ I) : ∃ J : List (Fin 3), J.map Fin.succ = I := by
  induction I with
  | nil => exact ⟨[],rfl⟩
  | cons i I ih =>
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero
      (show i ≠ 0 by intro he; exact h (List.mem_cons.mpr (.inl he.symm)))
    obtain ⟨J,rfl⟩ := ih (fun hm => h (List.mem_cons.mpr (.inr hm)))
    exact ⟨j::J,rfl⟩

variable {n : ℕ} {f : Scalar} {y : Three} {M : Lorentz} {E : Tetrad}
    {a b : Vec} {K : Set Vec} {D ε : ℝ}

theorem faceSum_eq (hf : ContDiffAt ℝ n f (plane y)) :
    faceSum n (f ∘ plane) y = sumSq n f (plane y) := by
  have hm : (faceBundle n).image (List.map Fin.succ) ⊆ bundle n := by
    intro I hi
    obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa [mem_bundle] using (mem_faceBundle _ _).mp hj
  have hz (I : List Slot) (hi : I ∈ bundle n)
      (h : I ∉ (faceBundle n).image (List.map Fin.succ)) :
      normSq (iter I f (plane y)) = 0 := by
    have ht : 0 ∈ I := by
      by_contra ht
      obtain ⟨J,rfl⟩ := succ_word ht
      exact h (Finset.mem_image.mpr ⟨J,by simpa [mem_faceBundle,mem_bundle] using hi,rfl⟩)
    rw [tangent_zero _ hf ((mem_bundle _ _).mp hi) ht,map_zero]
  rw [sumSq,← Finset.sum_subset hm hz,
    Finset.sum_image (List.map_injective_iff.mpr (Fin.succ_injective 3)).injOn]
  exact Finset.sum_congr rfl fun I hi =>
    congrArg normSq (tangent_eq I hf ((mem_faceBundle _ _).mp hi))

def traceSobolev (n : ℕ) (M : Lorentz) (E : Tetrad) (a b : Vec) :=
  ∫ y in faceBox a b,
    faceSum n (fun z => W M E (plane z) 3) y + faceSum n (fun z => W M E (plane z) 4) y

theorem SmoothBox.trace_eq (s : SmoothBox M E n a b) (hu : (0:ℝ) ∈ Icc (a 0) (b 0)) :
    traceSobolev n M E a b = faceOrder n M E a b := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hw := (s.reserve (plane_maps hu hy)).W_reg.of_le (Nat.cast_le.mpr (Nat.le_succ n))
  exact congrArg₂ (· + ·) (faceSum_eq (contDiffAt_pi.mp hw 3)) (faceSum_eq (contDiffAt_pi.mp hw 4))

theorem trace_coercive (n : ℕ) (hc : IsCompact K) (hk : K ⊆ patch) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : Lorentz} {E : Tetrad} {a b : Vec} {D ε : ℝ},
      SmoothBox M E n a b → (∀ i, a i < b i) → (0:ℝ) ∈ Icc (a 0) (b 0) →
      ShellNorms n M E (M.volumeOn (Icc a b)) K D ε →
      (∀ y ∈ faceBox a b, FrontAt M E (plane y)) → ∀ C : Cutoff,
      traceSobolev n M E a b ≤ A * M.faceFlux (hierarchy n C M E) a b 0 0 := by
  obtain ⟨A,hA,he⟩ := front_coercive n hc hk
  exact ⟨A,hA,fun s ht hu h hp C => (s.trace_eq hu).trans_le (he s ht hu h hp C)⟩

end Vacuum.Geometry.Spin.Spherical.Calc
