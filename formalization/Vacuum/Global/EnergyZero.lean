module

public import Vacuum.Global.EnergyLevel

/-!
# Local uniqueness for the transport–Maxwell error system

An arbitrarily small positive cutoff width reaches a full neighborhood
of the support point. Every boundary face has zero weighted current.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {p : Vec} {E L : Vec → ℝ} {P : Vec → Vec}

theorem cube (p : Vec) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall p r = Icc (fun i => p i - r) (fun i => p i + r) := by
  ext x
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr.le]
  constructor
  · intro h
    have hh (i) := h i
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hh
    exact ⟨fun i => by linarith only [(hh i).1],fun i => by linarith only [(hh i).2]⟩
  · intro h i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith only [h.1 i],by linarith only [h.2 i]⟩

theorem Estimate.zero (h : Estimate L E P p)
    (hs : ∀ᶠ x in 𝓝 p, L p < L x → E x = 0) :
    ∀ᶠ x in 𝓝 p, E x = 0 := by
  obtain ⟨η,hη,hp⟩ := h.prepare hs
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  rw [cube p hr] at hb
  let a : Vec := fun i => p i - r
  let b : Vec := fun i => p i + r
  let δ := min η (r^2)
  have hδ : 0 < δ := lt_min hη (sq_pos_of_pos hr)
  have hδ' : δ ≤ η := min_le_left _ _
  have hle : a ≤ b := fun i => by dsimp [a,b]; linarith
  have hf : Faces a b (weighted (cap L p δ) P) := by
    intro x hx i he
    rcases lt_or_ge (L p) (L x) with hl | hl
    · rw [weighted,(hb hx).1 hl,smul_zero]
    have he' : (x i - p i)^2 = r^2 := by
      rcases he with he | he <;> rw [he] <;> dsimp [a,b] <;> ring
    have hr' := radius_lower p x i
    have hz : cap L p δ x ≤ 0 := by
      unfold cap
      linarith only [hr',he',hl,show δ ≤ r^2 from min_le_right _ _]
    simp [weighted,cut,max_eq_right hz]
  have he := box_zero hle hf (fun _ hx => ((hb hx).2 δ hδ').1)
    (fun _ hx => ((hb hx).2 δ hδ').2.1)
  have hi : interior (Icc a b) ∈ 𝓝 p := by
    rw [interior_mem_nhds]
    exact (cube p hr) ▸ Metric.closedBall_mem_nhds p hr
  have h₀ : 0 < cap L p δ p := hδ.trans_eq (cap_center _ _ _).symm
  have hv := (cap_c1 h.level p δ).continuousAt.eventually (eventually_gt_nhds h₀)
  filter_upwards [hi,hv] with x hx hpos
  exact ((hb (interior_subset hx)).2 δ hδ').2.2 hpos (he _ hx)

theorem Dynamics.unique {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Vec} {F : Vec → Matrix4} {a : ι → Vec → ℝ} {Q : κ → Field}
    (h : Dynamics U p F a Q)
    (hl : ContDiffAt ℝ 1 L p) (hu : D U L p < 0) (he : D (column F 0 p) L p < 0)
    (hz : ∀ i : Fin 4, i ≠ 0 → D (column F i p) L p = 0)
    (hs : ∀ᶠ x in 𝓝 p, L p < L x → energy a Q x = 0) :
    ∀ᶠ x in 𝓝 p, energy a Q x = 0 :=
  (h.estimate hl hu he hz).zero hs

end Vacuum.Global.Restart
