module

public import Vacuum.Global.ODEChart
public import Mathlib.Topology.UnitInterval

/-!
# Joint dependence of a future-complete flow

The reference orbit can cross arbitrarily many smooth charts. Finite
subdivision of each compact time interval suffices. The initial points
need not fill an open subset of the phase space.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global

/-- Propagate a property along a compact interval. A step may start at
any point already reached, provided the whole step lies in one member
of the open time cover. -/
theorem propagate_interval (P : ℝ → Prop) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : P 0)
    (step : ∀ y ∈ Icc 0 t, ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → Icc a b ⊆ U → P a → P b) :
    P t := by
  choose U ho hm hs using (fun y : Icc (0 : ℝ) t => step y y.property)
  let c (y : Icc (0 : ℝ) t) : Set (Icc (0 : ℝ) t) := Subtype.val ⁻¹' U y
  have hcover : univ ⊆ ⋃ y, c y := fun y _ => mem_iUnion.mpr ⟨y,hm y⟩
  obtain ⟨p,hp₀,hp,⟨m,hm⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    ht (fun y => (ho y).preimage continuous_subtypeVal) hcover
  have hpP : ∀ n, P (p n) := by
    intro n
    induction n with
    | zero => rwa [hp₀]
    | succ n ih =>
      obtain ⟨y,hy⟩ := hsub n
      apply hs y _ _ (p n).property.1 (hp (Nat.le_succ n)) _ ih
      intro z hz
      have hz' : z ∈ Icc 0 t := ⟨(p n).property.1.trans hz.1,
        hz.2.trans (p (n+1)).property.2⟩
      exact hy (show (⟨z,hz'⟩ : Icc (0 : ℝ) t) ∈ Icc (p n) (p (n+1)) from ⟨hz.1,hz.2⟩)
  rw [← hm m le_rfl]
  exact hpP m

namespace ODEChart
variable {X E I α : Type*} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {A : I → ODEChart X E} {g : ℝ → X} {F : α → ℝ → X} {l : Filter α} {t : ℝ}

/-- Convergence at an arbitrary fixed time using only initial convergence.
All fields below are on the smooth phase space. -/
theorem fixed_time (cover : ∀ x, ∃ i, x ∈ (A i).e.source)
    (href : ∀ i, (A i).Solves g)
    (hf : ∀ i, ∀ᶠ y in l, (A i).Solves (F y))
    (hinit : Tendsto (fun y => F y 0) l (𝓝 (g 0)))
    (ht : 0 ≤ t) :
    Tendsto (fun y => F y t) l (𝓝 (g t)) := by
  refine propagate_interval (fun s => Tendsto (fun y => F y s) l (𝓝 (g s))) ht hinit ?_
  intro s hs
  obtain ⟨i,hi⟩ := cover (g s)
  obtain ⟨R,K,U,_,hsub,hK,ho,hsU,htube⟩ := local_tube (href i) hs.1 hi
  refine ⟨U, ho, hsU, ?_⟩
  intro a b ha hab habU hstart
  have ht' : Tendsto (fun _ : α => b) l (𝓝[Icc a b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,
      Eventually.of_forall fun _ => right_mem_Icc.mpr hab⟩
  exact tube_tendsto (hf i) (href i) hK hsub ha (right_mem_Icc.mpr hab)
    (fun u hu => htube u (habU hu) (ha.trans hu.1)) hstart ht'

/-- Uniqueness in the locally Lipschitz atlas follows even without
specifying a preferred choice of solution for each starting point. -/
theorem unique (cover : ∀ x, ∃ i, x ∈ (A i).e.source)
    {f : ℝ → X} (hg : ∀ i, (A i).Solves g) (hf : ∀ i, (A i).Solves f)
    (hinit : f 0 = g 0) : EqOn f g (Ici 0) := by
  intro t ht
  have h : Tendsto (fun _ : Unit => f 0) (pure ()) (𝓝 (g 0)) := by
    rw [hinit]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds
    (fixed_time (F := fun _ => f) cover hg (fun i => Eventually.of_forall fun _ => hf i) h ht)

/-- Joint time and initial-state dependence on the full future half-line. -/
theorem joint_time (cover : ∀ x, ∃ i, x ∈ (A i).e.source)
    (href : ∀ i, (A i).Solves g)
    (hf : ∀ i, ∀ᶠ y in l, (A i).Solves (F y))
    (hinit : Tendsto (fun y => F y 0) l (𝓝 (g 0)))
    {τ : α → ℝ} (ht : 0 ≤ t) (hτ : Tendsto τ l (𝓝 t)) (hτ₀ : ∀ᶠ y in l, 0 ≤ τ y) :
    Tendsto (fun y => F y (τ y)) l (𝓝 (g t)) := by
  obtain ⟨i,hi⟩ := cover (g t)
  obtain ⟨R,K,U,_,hsub,hK,ho,htU,htube⟩ := local_tube (href i) ht hi
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds htU)
  let a := max 0 (t-r)
  let b := t+r
  have ha : 0 ≤ a := le_max_left _ _
  have hat : a ≤ t := max_le ht (sub_le_self _ hr.le)
  have htb : t ≤ b := le_add_of_nonneg_right hr.le
  have habU : Icc a b ⊆ U := by
    intro u hu
    apply hb
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have hlow := (le_max_right _ _).trans hu.1
    have hupp := hu.2
    unfold b at hupp
    constructor <;> linarith
  have hτ' : Tendsto τ l (𝓝[Icc a b] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hτ, ?_⟩
    filter_upwards [hτ.eventually (Icc_mem_nhds (sub_lt_self t hr) (lt_add_of_pos_right t hr)),
      hτ₀] with y hy hy₀
    exact ⟨max_le hy₀ hy.1, hy.2⟩
  exact tube_tendsto (hf i) (href i) hK hsub ha ⟨hat,htb⟩
    (fun u hu => htube u (habU hu) (ha.trans hu.1))
    (fixed_time cover href hf hinit ha) hτ'

/-- Application to an arbitrary continuously parametrized set of initial
points. Joint dependence is a conclusion for every selection of solutions. -/
theorem continuous_flow [TopologicalSpace α] {S : Set α}
    (cover : ∀ x, ∃ i, x ∈ (A i).e.source)
    (hf : ∀ y ∈ S, ∀ i, (A i).Solves (F y))
    (hinit : ContinuousOn (fun y => F y 0) S) :
    ContinuousOn (Function.uncurry F) (S ×ˢ Ici 0) := by
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  let L := 𝓝[S ×ˢ Ici (0 : ℝ)] (y,t)
  have hy' : Tendsto Prod.fst L (𝓝[S] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => h.1⟩
  have ht' : Tendsto Prod.snd L (𝓝 t) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ v in L, v.1 ∈ S ∧ 0 ≤ v.2 := eventually_mem_nhdsWithin
  exact joint_time (F := fun v : α × ℝ => F v.1) cover (hf y hy)
    (fun i => hs.mono fun v hv => hf _ hv.1 i)
    ((hinit y hy).tendsto.comp hy') ht ht' (hs.mono fun _ hv => hv.2)

end ODEChart
end Vacuum.Global
