module

public import Vacuum.Global.DiamondPast
public import Vacuum.Global.MarkedCone

/-!
# The model realizes the full attached marking

The positive cuts are exactly the nonvertex points of the attached
boundary reached by past chains. This identifies the preceding analytic,
causal and geometric examples on the same physical events and labels.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace Vacuum.Global.Diamond
open Geometry
local notation "η" => Geometry.minkowski

def edge (v : NullCone) : Vec := (1 + 2 * v.val 0)⁻¹ • v.val
def raw (x : Vec) : Vec := (1 - 2 * x 0)⁻¹ • x

theorem null_factor {x : Vec} (hq : Q x = 0) : Ω x = 1 - 2 * x 0 := by
  have hn : η x x = 0 := neg_eq_zero.mp hq
  simp [Ω,Q,time_eta,eta_time,show timeAxis 0 = 1 from rfl,hn]
  ring

theorem edge_time (v : NullCone) : edge v 0 = r (v.val 0) := by
  simp [edge,r,div_eq_inv_mul]

theorem edge_margin (v : NullCone) :
    1 - 2 * edge v 0 = (1 + 2 * v.val 0)⁻¹ := by
  have hn := (den_pos v.property.1).ne'
  rw [edge_time,r]
  field_simp
  ring

theorem raw_edge (v : NullCone) : raw (edge v) = v.val := by
  rw [raw,edge_margin,inv_inv,edge,smul_inv_smul₀ (den_pos v.property.1).ne']

theorem edge_cont (v : NullCone) : ContinuousAt edge v := by
  have hc : ContinuousAt (fun z : NullCone => z.val 0) v :=
    ((continuous_apply 0).comp continuous_subtypeVal).continuousAt
  exact ((continuousAt_const.add (continuousAt_const.mul hc)).inv₀
    (den_pos v.property.1).ne').smul continuous_subtypeVal.continuousAt

theorem raw_cont (v : NullCone) : ContinuousAt raw (edge v) := by
  have h : 1 - 2 * edge v 0 ≠ 0 := by
    rw [edge_margin]
    exact inv_ne_zero (den_pos v.property.1).ne'
  exact ((continuousAt_const.sub (continuousAt_const.mul (continuous_apply 0).continuousAt)).inv₀ h).smul
    continuousAt_id

theorem edge_embedding : IsEmbedding edge := by
  constructor
  · apply isInducing_iff_nhds.mpr
    intro x
    apply le_antisymm (tendsto_iff_comap.mp (edge_cont x))
    apply tendsto_id'.mp
    apply tendsto_subtype_rng.mpr
    have h := (raw_cont x).tendsto.comp (tendsto_comap (f := edge) (x := 𝓝 (edge x)))
    simpa [Function.comp_def,raw_edge] using h
  intro x y he
  apply Subtype.ext
  rw [← raw_edge x,← raw_edge y,he]

theorem edge_mark (v : NullCone) : edge v ∈ mark := by
  have hq : Q (edge v) = 0 := by simp [Q,edge,v.property.2]
  have hp : 0 < Ω (edge v) := by
    rw [null_factor hq,edge_margin]
    exact inv_pos.mpr (den_pos v.property.1)
  have ht : 0 ≤ edge v 0 := by
    rw [edge_time,r]
    exact div_nonneg v.property.1 (den_pos v.property.1).le
  have hle : edge v 0 ≤ 1 := by rw [edge_time]; linarith [r_bound v.property.1]
  have hb := (Q_norm hq.ge ht).trans hle
  exact ⟨⟨by simpa [mem_closedBall] using hb,ht⟩,hq,hp⟩

theorem edge_range : range edge = mark := by
  apply Subset.antisymm (range_subset_iff.mpr edge_mark)
  intro x hx
  have hn : 0 < 1 - 2 * x 0 := (null_factor hx.2.1) ▸ hx.2.2
  have hq : η x x = 0 := neg_eq_zero.mp hx.2.1
  have hu : raw x ∈ nullCone :=
    ⟨mul_nonneg (inv_nonneg.mpr hn.le) hx.1.2,by simp [raw,hq]⟩
  refine ⟨⟨_,hu⟩,?_⟩
  have he : 1 + 2 * raw x 0 = (1 - 2 * x 0)⁻¹ := by
    simp [raw]
    field_simp
    ring
  change (1 + 2 * raw x 0)⁻¹ • raw x = x
  rw [he,inv_inv,raw,smul_inv_smul₀ hn.ne']

theorem edge_radial {s : ℝ} (hs : 0 ≤ s) (ξ : Sky) :
    edge (NullCone.radial hs ξ) = point s ξ.val := by
  rw [edge,NullCone.radial_time]
  change _ • (s • ξ.val) = _
  rw [smul_smul,point,r,div_eq_inv_mul]

def cone : A.MarkedCone Vec where
  attach := Subtype.val
  edge := edge
  interior := IsEmbedding.subtypeVal
  boundary := edge_embedding
  disjoint := by
    rw [edge_range]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ hx
    exact x.property.2.2.1.ne' hx.2.1
  family := family
  charts := by
    intro s hs ξ
    refine ⟨Subtype.ext ξ.sky_center,ξ.sky_unit,id,⟨continuousWithinAt_id,?_⟩,?_⟩
    · intro z hz hp
      have hd := ((family s hs ξ).point.inside z hz hp).1
      exact ((A.base _).right_inv hd).symm
    intro t ht y hy
    rw [edge_radial]
    rfl

theorem cone_mark : cone.mark = mark := edge_range

theorem cone_past : A.ambient.PastEndpoints cone.attach cone.mark := by
  rw [cone_mark]
  exact marked_past

theorem cone_end : CompleteEnd cone.lengths := cone.complete sequence

theorem cone_normal {s : ℝ} (hs : 0 < s) (ξ : Sky) :
    ∃ f, (family s hs ξ).point.Starts f ∧ A.Geodesic (Ioi 0) f ∧
      Tendsto (Subtype.val ∘ A.π ∘ f) (𝓝[>] 0) (𝓝 (point s ξ.val)) := by
  rw [← edge_radial hs.le]
  exact cone.full_normals nc hs ξ

theorem all_extensions_surjective {Y J B : Type*} [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [TopologicalSpace B]
    {N : Ambient Y J} {φ : OpenPartialHomeomorph U Y} {attach : Y → B} {m : Set B}
    (hi : A.IsometricImage N φ) (hp : N.PastEndpoints attach m)
    (hc : Ambient.Collared attach m φ.target) : Function.Surjective φ :=
  hi.surjective nc hp hc

end Vacuum.Global.Diamond
