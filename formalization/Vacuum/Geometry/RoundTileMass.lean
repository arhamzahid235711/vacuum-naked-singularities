module

public import Vacuum.Geometry.RoundValue
public import Vacuum.Geometry.RayUpgrade
import Mathlib.Tactic.FinCases

/-!
Disintegration on an arbitrary compact reached part in the two
null coordinates times the stereographic square. No estimates on
unreached angular slices or on a surrounding rectangle enter.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Round

open Set MeasureTheory Calc

abbrev BasePlane := ℝ × ℝ

def cutMap : Vec ≃ᵐ BasePlane × Point := separate.trans MeasurableEquiv.prodAssoc.symm

def tile (T : Set BasePlane) : Set Vec := cutMap ⁻¹' (T ×ˢ disk)

theorem cutMap_preserving : MeasurePreserving cutMap volume volume :=
  separate_preserving.trans (measurePreserving_prodAssoc volume volume volume).symm

theorem cutMap_symm (p : BasePlane) (z : Point) : cutMap.symm (p,z) = place p.1 p.2 z :=
  separate_symm _ _ _

theorem cutMap_place (u v : ℝ) (z : Point) : cutMap (place u v z) = ((u,v),z) := by
  rw [← show cutMap.symm ((u,v),z) = place u v z from cutMap_symm _ _,cutMap.apply_symm_apply]

theorem tile_mem {T : Set BasePlane} {u v : ℝ} {z : Point} :
    place u v z ∈ tile T ↔ (u,v) ∈ T ∧ z ∈ disk := by
  simp only [tile,mem_preimage,cutMap_place,mem_prod]

theorem tile_iff {T : Set BasePlane} {x : Vec} :
    x ∈ tile T ↔ (x 0,x 1) ∈ T ∧ angles x ∈ disk := by
  have he : place (x 0) (x 1) (angles x) = x := by funext i; fin_cases i <;> rfl
  exact (congrArg (· ∈ tile T) he.symm).to_iff.trans tile_mem

theorem tile_compact {T : Set BasePlane} (ht : IsCompact T) : IsCompact (tile T) := by
  have he : tile T = cutMap.symm '' (T ×ˢ disk) := by
    ext x
    exact ⟨fun h => ⟨cutMap x,h,cutMap.symm_apply_apply x⟩,by
      rintro ⟨y,hy,rfl⟩
      simpa only [tile,mem_preimage,cutMap.apply_symm_apply] using hy⟩
  have hc : Continuous cutMap.symm := by
    apply continuous_pi
    intro i
    change Continuous (fun p : BasePlane × Point => cutMap.symm (p.1,p.2) i)
    simp only [cutMap_symm]
    fin_cases i <;> simp [place] <;> fun_prop
  rw [he]
  exact (ht.prod isCompact_Icc).image hc

variable {T : Set BasePlane} {K : Set Vec} {F : Vec → ℝ}

theorem tile_on (hs : tile T ⊆ K) {p : BasePlane} (hp : p ∈ T) :
    onTile K p.1 p.2 := fun _ hz => hs (tile_mem.mpr ⟨hp,hz⟩)

theorem tile_integral (ht : MeasurableSet T) (hi : IntegrableOn F (tile T)) :
    IntegrableOn (fun p : BasePlane => slice p.1 p.2 F) T ∧
    (∫ x in tile T, F x) = ∫ p in T, slice p.1 p.2 F := by
  have hm := (cutMap_preserving.restrict_preimage (ht.prod disk_measurable)).symm
  rw [Measure.volume_eq_prod BasePlane Point,← Measure.prod_restrict] at hm
  have h := (hm.integrable_comp_emb cutMap.symm.measurableEmbedding).mpr hi
  have he : (F ∘ cutMap.symm) = fun z : BasePlane × Point => F (place z.1.1 z.1.2 z.2) := by
    funext z
    rw [Function.comp_apply,← cutMap_symm z.1 z.2]
  have he' := hm.integral_comp' F
  rw [he] at h
  refine ⟨?_,?_⟩
  · exact h.integral_prod_left
  · exact he'.symm.trans ((congrArg (fun f => ∫ x, f x ∂(volume.restrict T).prod
      (volume.restrict disk)) he).trans (integral_prod (fun z : BasePlane × Point =>
        F (place z.1.1 z.1.2 z.2)) h))

end Vacuum.Geometry.Spin.Spherical.Round
