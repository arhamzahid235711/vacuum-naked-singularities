module

public import Vacuum.Cap.Atlas

/-! Passage of vector fields and coordinate transitions on classical
patches. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

/-- Four extracted components of one vector or coordinate map. -/
def VectorLimit (F : ℕ → Vec → Vec) (G : Vec → Vec) (U : Set Vec) (k : ℕ) : Prop :=
  ∀ i, ∃ g, Limits false k (fun n x => F n x i) U g ∧ (fun x => G x i) = g []

theorem vector {F : ℕ → Vec → Vec} {U : Set Vec} {k : ℕ}
    {g : Fin 4 → List (Fin 4) → Vec → ℝ}
    (h : ∀ i, Limits false k (fun n x => F n x i) U (g i)) :
    VectorLimit F (fun x i => g i [] x) U k :=
  fun i => ⟨g i,h i,rfl⟩

theorem dCoord {G : Vec → Vec} {x : Vec} (h : DifferentiableAt ℝ G x)
    (i : Fin 4) (a : Vec) :
    D a (fun y => G y i) x = D a G x i := by
  have he := D_comp (g := coord i) a (coord i).differentiableAt h
  rw [show D (D a G x) (coord i) (G x) = D a G x i by
    unfold D
    rw [(coord i).hasFDerivAt.fderiv]
    rfl] at he
  exact he

namespace VectorLimit

variable {F : ℕ → Vec → Vec} {G : Vec → Vec} {U : Set Vec} {k : ℕ}
     {x : Vec} {y : ℕ → Vec}

theorem openSet (h : VectorLimit F G U k) : IsOpen U := by
  obtain ⟨g,hg,_⟩ := h 0
  exact hg.bounds.openSet

theorem regular (h : VectorLimit F G U k) (hx : x ∈ U) : ContDiffAt ℝ k G x := by
  apply contDiffAt_pi.mpr
  intro i
  obtain ⟨g,hg,he⟩ := h i
  rw [he]
  exact hg.smoothOn.contDiffAt (h.openSet.mem_nhds hx)

theorem diff (h : VectorLimit F G U k) (hx : x ∈ U) :
    ∀ᶠ n in atTop, DifferentiableAt ℝ (F n) x := by
  suffices H : ∀ᶠ n in atTop, ∀ i, DifferentiableAt ℝ (fun z => F n z i) x from
    H.mono fun n hn => differentiableAt_pi.mpr hn
  rw [Filter.eventually_all]
  intro i
  obtain ⟨g,hg,_⟩ := h i
  exact (hg.bounds.diff (admits_nil _ _)).mono fun _ hn => hn x hx

theorem moving (h : VectorLimit F G U k) (hx : x ∈ U)
    (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => F n (y n)) atTop (𝓝 (G x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨g,hg,he⟩ := h i
  rw [show G x i = g [] x from congrFun he x]
  exact hg.moving (admits_nil _ _) hx hy

theorem derivative (h : VectorLimit F G U k) (hk : 1 ≤ k) (hx : x ∈ U) :
    Tendsto (fun n => fderiv ℝ (F n) x) atTop (𝓝 (fderiv ℝ G x)) := by
  have hd : DifferentiableAt ℝ G x :=
    (h.regular hx).differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt hk))
  refine column_limit fun a => tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨g,hg,he⟩ := h i
  have ht := (hg.ordinary (w := [a]) hk).tendsto_at hx
  rw [← he] at ht
  simp only [jet_cons,jet_nil,dCoord hd] at ht
  refine ht.congr' ?_
  filter_upwards [h.diff hx] with n hn using dCoord hn i (axis a)

theorem direction (h : VectorLimit F G U k) (hk : 1 ≤ k) (hx : x ∈ U) (u : Vec) :
    Tendsto (fun n => D u (F n) x) atTop (𝓝 (D u G x)) :=
  eval_limit (h.derivative hk hx) (tendsto_const_nhds (x := u))

end VectorLimit

end Vacuum.Cap
