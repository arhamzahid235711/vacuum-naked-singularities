module

public import Vacuum.Global.Conformal

/-!
# Compactified chart bounds for every null direction

The compact set may meet conformal infinity. On it, the rescaled metric
is Lorentzian and T is strictly temporal on all future null directions.
All constants are obtained by compactness of the normalized null shell.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace Vacuum.Global

theorem compact_sublevel {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hk : IsCompact K) {f g : X → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    IsCompact {x | x ∈ K ∧ f x ≤ g x} :=
  hk.of_isClosed_subset (hk.isClosed.isClosed_le hf hg) (fun _ hx => hx.1)

theorem null_scale {D : CoordinateData} {x v : R4} {r : ℝ} (hn : D.null x v) (hr : 0 < r) :
    D.null x (r • v) := by
  constructor
  · simp [map_smul, hn.1]
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hr hn.2

theorem hessian_scale (D : CoordinateData) (T : R4 → ℝ) (x v : R4) (r : ℝ) :
    hessian D T x (r • v) = r ^ 2 * hessian D T x v := by
  unfold hessian
  simp [map_smul]
  ring

/-- Regular geometry on a compact set in a compactified coordinate patch.
The functions Ω and m may vanish on the edge. -/
structure CompactRegion where
  K : Set R4
  compact : IsCompact K
  D : CoordinateData
  T : R4 → ℝ
  Ω : R4 → ℝ
  m : R4 → ℝ
  levi : ∀ x ∈ K, D.LeviAt x
  time : ∀ x ∈ K, ContDiffAt ℝ 2 T x
  factor : ∀ x ∈ K, ContDiffAt ℝ 1 Ω x
  past : ∀ x ∈ K, ContDiffAt ℝ 1 m x
  temporal : ∀ x ∈ K, ∀ v, D.null x v → 0 < fderiv ℝ T x v

namespace CompactRegion
variable (L : CompactRegion)

/-- A closed presentation of the unit null shell. Timelike
nonorthogonality upgrades the weak time sign to a strict one. -/
def shell : Set (R4 × R4) := {p |
  (p ∈ L.K ×ˢ sphere (0 : R4) 1 ∧ |L.D.g p.1 p.2 p.2| ≤ 0) ∧
    L.D.g p.1 (L.D.T p.1) p.2 ≤ 0}

theorem shell_iff {p : R4 × R4} :
    p ∈ L.shell ↔ p.1 ∈ L.K ∧ ‖p.2‖ = 1 ∧ L.D.null p.1 p.2 := by
  constructor
  · rintro ⟨⟨⟨hx,hu⟩,hzero⟩,hτ⟩
    have hn : ‖p.2‖ = 1 := by simpa [mem_sphere] using hu
    have hv : p.2 ≠ 0 := fun he => by simp [he] at hn
    have hq := abs_nonpos_iff.mp hzero
    have hL := L.levi p.1 hx
    exact ⟨hx,hn,hq,hτ.lt_of_ne (hL.signature.null_pair_ne hL.orient hq hv)⟩
  rintro ⟨hx,hu,hv⟩
  exact ⟨⟨⟨hx,by simpa [mem_sphere]⟩, abs_nonpos_iff.mpr hv.1⟩,hv.2.le⟩

theorem shell_compact : IsCompact L.shell := by
  let V := L.K ×ˢ sphere (0 : R4) 1
  have hc : IsCompact V := L.compact.prod (isCompact_sphere _ _)
  have hg : ContinuousOn (fun p : R4 × R4 => L.D.g p.1) V :=
    fun p hp => ((L.levi _ hp.1).metric.comp (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have ht : ContinuousOn (fun p : R4 × R4 => L.D.T p.1) V :=
    fun p hp => ((L.levi _ hp.1).time.comp (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have h₂ : ContinuousOn Prod.snd V := continuous_snd.continuousOn
  have hQ := ((hg.clm_apply h₂).clm_apply h₂).abs
  have hS := (hg.clm_apply ht).clm_apply h₂
  have hsub := compact_sublevel hc hQ (continuousOn_const (c := 0))
  exact compact_sublevel hsub (hS.mono (fun _ hp => hp.1)) continuousOn_const

theorem time_derivative {x : R4} (hx : x ∈ L.K) :
    ContDiffAt ℝ 1 (fderiv ℝ L.T) x :=
  (L.time x hx).fderiv_right (by norm_num)

theorem time_cont : ContinuousOn L.T L.K :=
  fun x hx => (L.time x hx).continuousAt.continuousWithinAt

theorem factor_cont : ContinuousOn L.Ω L.K :=
  fun x hx => (L.factor x hx).continuousAt.continuousWithinAt

theorem past_cont : ContinuousOn L.m L.K :=
  fun x hx => (L.past x hx).continuousAt.continuousWithinAt

theorem shell_control : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ L.shell,
    1 ≤ C * fderiv ℝ L.T p.1 p.2 ∧
    |fderiv ℝ L.Ω p.1 p.2| ≤ C * fderiv ℝ L.T p.1 p.2 ∧
    hessian L.D L.T p.1 p.2 ≤ C * (fderiv ℝ L.T p.1 p.2) ^ 2 := by
  have hk {p : R4 × R4} (hp : p ∈ L.shell) := (L.shell_iff.mp hp).1
  have hv : ContinuousOn Prod.snd L.shell := continuous_snd.continuousOn
  have ht : ContinuousOn (fun p : R4 × R4 => fderiv ℝ L.T p.1) L.shell :=
    fun p hp => ((L.time_derivative (hk hp)).continuousAt.comp
      (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have hΩ : ContinuousOn (fun p : R4 × R4 => fderiv ℝ L.Ω p.1) L.shell :=
    fun p hp => (((L.factor _ (hk hp)).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have h₂ : ContinuousOn (fun p : R4 × R4 => fderiv ℝ (fderiv ℝ L.T) p.1) L.shell :=
    fun p hp => (((L.time_derivative (hk hp)).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
      (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have hΓ : ContinuousOn (fun p : R4 × R4 => L.D.Γ p.1) L.shell :=
    fun p hp => ((L.levi _ (hk hp)).symbol.comp (f := Prod.fst)
      continuousAt_fst).continuousWithinAt
  have hH : ContinuousOn (fun p : R4 × R4 => hessian L.D L.T p.1 p.2) L.shell :=
    ((h₂.clm_apply hv).clm_apply hv).sub (ht.clm_apply ((hΓ.clm_apply hv).clm_apply hv))
  let w := fun p : R4 × R4 => fderiv ℝ L.T p.1 p.2
  have hw : ContinuousOn w L.shell := ht.clm_apply hv
  have hp : ∀ p ∈ L.shell, 0 < w p :=
    fun p hy => L.temporal p.1 (hk hy) _ (L.shell_iff.mp hy).2.2
  obtain ⟨A,hA⟩ := L.shell_compact.bddAbove_image
    ((continuousOn_const (c := 1)).div hw (fun p hy => (hp p hy).ne'))
  obtain ⟨B,hB⟩ := L.shell_compact.bddAbove_image
    ((hΩ.clm_apply hv).abs.div hw (fun p hy => (hp p hy).ne'))
  obtain ⟨C,hC⟩ := L.shell_compact.bddAbove_image
    (hH.div (hw.pow 2) (fun p hy => pow_ne_zero 2 (hp p hy).ne'))
  let M := max 1 (max A (max B C))
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  refine ⟨M,hM,?_⟩
  intro p hy
  have hA' : A ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC : max B C ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  exact ⟨(div_le_iff₀ (hp p hy)).mp ((hA (mem_image_of_mem _ hy)).trans hA'),
    (div_le_iff₀ (hp p hy)).mp
      ((hB (mem_image_of_mem _ hy)).trans ((le_max_left _ _).trans hBC)),
    (div_le_iff₀ (sq_pos_of_pos (hp p hy))).mp
      ((hC (mem_image_of_mem _ hy)).trans ((le_max_right _ _).trans hBC))⟩

/-- Uniform control for every nonzero future null direction with arbitrary
positive normalization. -/
theorem control : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ L.K, ∀ v, L.D.null x v →
    ‖v‖ ≤ C * fderiv ℝ L.T x v ∧
    |fderiv ℝ L.Ω x v| ≤ C * fderiv ℝ L.T x v ∧
    hessian L.D L.T x v ≤ C * (fderiv ℝ L.T x v) ^ 2 := by
  obtain ⟨C,hC,hs⟩ := L.shell_control
  refine ⟨C,hC,?_⟩
  intro x hx v hn
  let r := ‖v‖
  let u := r⁻¹ • v
  have hr : 0 < r := norm_pos_iff.mpr hn.ne_zero
  have hu : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hp : (x,u) ∈ L.shell :=
    L.shell_iff.mpr ⟨hx,hu,null_scale hn (inv_pos.mpr hr)⟩
  obtain ⟨h₁,h₂,h₃⟩ := hs _ hp
  have he : r • u = v := smul_inv_smul₀ hr.ne' _
  rw [← he,norm_smul,hu,Real.norm_eq_abs,abs_of_pos hr,map_smul,smul_eq_mul,
    map_smul (fderiv ℝ L.Ω x) r u, smul_eq_mul, abs_mul, abs_of_pos hr,hessian_scale,mul_pow]
  have ht := mul_le_mul_of_nonneg_left h₁ hr.le
  have hΩ := mul_le_mul_of_nonneg_left h₂ hr.le
  have hh := mul_le_mul_of_nonneg_left h₃ (sq_nonneg r)
  exact ⟨by linarith only [ht], by linarith only [hΩ], by linarith only [hh]⟩

def level (ε δ : ℝ) := {x | (x ∈ L.K ∧ ε ≤ L.Ω x) ∧ δ ≤ L.m x}

theorem level_compact (ε δ : ℝ) : IsCompact (L.level ε δ) :=
  compact_sublevel (compact_sublevel L.compact (continuousOn_const (c := ε)) L.factor_cont)
    continuousOn_const (L.past_cont.mono fun _ hx => hx.1)

end CompactRegion
end Vacuum.Global
