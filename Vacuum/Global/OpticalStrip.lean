module

public import Vacuum.Global.OpticalGradient

/-!
# Physical affine duration along the optical strip of MS-R1

The displacement parameter d along K is a chart quantity. The physical
duration paired to the generator of the actual marked cut is d times
dv(L). An ordinary coordinate margin around each interior event suffices
to exclude continuations in other charts of the ambient spacetime.
-/

@[expose] public section
noncomputable section
open Filter Topology Set
namespace Vacuum.Global.Ambient
variable {Y J : Type*} [TopologicalSpace Y] (N : Ambient Y J)

/-- K is constant in these coordinates. The linear coordinate u can have
an arbitrary affine origin, accounted for by its value at x. -/
structure OpticalStrip where
  i : J
  x : R4
  screen : NullScreen ((N.data i).g x) ((N.data i).T x)
  v : R4 → ℝ
  K : R4
  u : R4 →L[ℝ] ℝ
  d : ℝ
  depth : 0 < d
  advance : u K = 1
  optical : ∀ a ∈ Ico (0 : ℝ) d, OpticalAt (N.data i) v K (x + a • K)
  regular : ∀ a ∈ Ico (0 : ℝ) d, ContDiffAt ℝ 1 (N.data i).Γ (x + a • K)
  inside : ∀ a ∈ Ioo (0 : ℝ) d, x + a • K ∈ (N.base i).target
  rate : 0 < fderiv ℝ v x screen.L
  margin : ∀ y, ∃ W ∈ 𝓝 y, ∃ δ > (0 : ℝ), ∀ z ∈ W, z ∈ (N.base i).source →
    u (N.base i z) ≤ u x + d - δ

namespace OpticalStrip
variable {N} (R : N.OpticalStrip)

def k := fderiv ℝ R.v R.x R.screen.L
def normalLength := N.length R.i (R.x,R.screen.normal)
def velocity := R.k⁻¹ • R.K
def z (s : ℝ) := R.x + s • R.velocity

theorem k_pos : 0 < R.k := R.rate
theorem bound_pos : 0 < R.k * R.d := mul_pos R.k_pos R.depth

theorem initial : OpticalAt (N.data R.i) R.v R.K R.x := by
  simpa using R.optical 0 (left_mem_Ico.mpr R.depth)

theorem z_eq (s : ℝ) : R.z s = R.x + (s/R.k) • R.K := by
  rw [z,velocity,smul_smul,div_eq_mul_inv]

theorem coord (s : ℝ) : R.u (R.z s) = R.u R.x + s / R.k := by
  rw [z_eq,map_add,map_smul,smul_eq_mul,R.advance,mul_one]

theorem param {s : ℝ} (hs : s < R.k * R.d) : s/R.k < R.d := by
  rw [div_lt_iff₀ R.k_pos,mul_comm]
  exact hs

theorem smooth {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (R.k * R.d)) :
    ContDiffAt ℝ 1 (N.data R.i).Γ (R.z s) := by
  rw [R.z_eq]
  exact R.regular _ ⟨div_nonneg hs.1 R.k_pos.le,R.param hs.2⟩

theorem in_chart {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (R.k * R.d)) :
    R.z s ∈ (N.base R.i).target := by
  rw [R.z_eq]
  exact R.inside _ ⟨div_pos hs.1 R.k_pos,R.param hs.2⟩

theorem accel_zero {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (R.k * R.d)) :
    (N.data R.i).acceleration (R.z s) R.velocity = 0 := by
  have ho := R.optical (s/R.k) ⟨div_nonneg hs.1 R.k_pos.le,R.param hs.2⟩
  simp [CoordinateData.acceleration,z_eq,velocity,ho.affine]

theorem z_deriv (s : ℝ) : HasDerivAt R.z R.velocity s := by
  unfold z
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const R.velocity).const_add R.x

def strip : N.RegularStrip R.i where
  b := R.k * R.d
  z := R.z
  v := fun _ => R.velocity
  pos := R.bound_pos
  inside := fun _ ht => R.in_chart ht
  entrance := ((R.z_deriv _).continuousAt.prodMk continuousAt_const).continuousWithinAt
  regular := fun _ ht => R.smooth ht
  velocity := fun t _ => R.z_deriv t
  acceleration := fun t ht => by
    rw [R.accel_zero (Ioo_subset_Ico_self ht)]
    exact hasDerivAt_const _ _

theorem missing : R.strip.Missing := by
  rintro ⟨y,hy⟩
  obtain ⟨W,hW,δ,hδ,hmargin⟩ := R.margin y
  have ha : Tendsto (R.u ∘ R.z) (𝓝[<] R.strip.b) (𝓝 (R.u (R.z R.strip.b))) :=
    (R.u.continuous.continuousAt.comp (R.z_deriv _).continuousAt).continuousWithinAt
  have hlim : R.u (R.z R.strip.b) = R.u R.x + R.d := by
    rw [R.coord]
    change _ + R.k * R.d / R.k = _
    rw [mul_div_cancel_left₀ _ R.k_pos.ne']
  have hle : R.u (R.z R.strip.b) ≤ R.u R.x + R.d - δ := by
    apply le_of_tendsto ha
    filter_upwards [hy.eventually hW,Ioo_mem_nhdsLT R.strip.pos] with t ht htb
    have hz := R.in_chart htb
    have hu := hmargin (R.strip.curve t) ht ((N.base R.i).map_target hz)
    change R.u (N.base R.i ((N.base R.i).symm (R.z t))) ≤ _ at hu
    rw [(N.base R.i).right_inv hz] at hu
    exact hu
  linarith

theorem length_at_stationary [T2Space Y]
    (h₁ : fderiv ℝ R.v R.x R.screen.e₁ = 0)
    (h₂ : fderiv ℝ R.v R.x R.screen.e₂ = 0) :
    R.normalLength = ENNReal.ofReal (R.k * R.d) := by
  have hn : R.screen.normal = R.velocity :=
    R.initial.normalized R.screen R.rate h₁ h₂
  have he : R.strip.α 0 = (R.x,R.screen.normal) := by
    change (R.z 0,R.velocity) = _
    simp [z,hn]
  rw [normalLength,← he]
  exact R.strip.length_exact R.missing

end OpticalStrip
end Vacuum.Global.Ambient
