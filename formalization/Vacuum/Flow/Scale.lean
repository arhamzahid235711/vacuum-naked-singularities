module

public import Vacuum.Band.Profile
public import Vacuum.Geometry.Area

/-!
# Determinant normalization of a positive cut at positive distance
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Vacuum.Flow.Optical
open Geometry

def normalize (p : Screen × ℝ) : Band.Profile :=
  ((p.2^2)⁻¹ • p.1,conformal p.1,area p.1 / p.2)

theorem normalize_reg {p : Screen × ℝ} (h : 0 < p.1.det) (hs : 0 < p.2) :
    ContDiffAt ℝ 2 normalize p := by
  have hd : ContDiff ℝ 2 (fun z : Screen × ℝ => z.1.det) := by
    simp only [Matrix.det_fin_two]
    have he (i j : Fin 2) : ContDiff ℝ 2 (fun z : Screen × ℝ => z.1 i j) :=
      (Band.elem i j).contDiff.comp contDiff_fst
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hr : ContDiffAt ℝ 2 (fun z : Screen × ℝ => area z.1) p :=
    (hd.contDiffAt.sqrt h.ne').sqrt (Real.sqrt_pos.mpr h).ne'
  have hp := area_pos h
  exact (((contDiffAt_snd.pow 2).inv (pow_ne_zero _ hs.ne')).smul contDiffAt_fst).prodMk
    ((((hr.pow 2).inv (pow_ne_zero _ hp.ne')).smul contDiffAt_fst).prodMk
      (hr.div contDiffAt_snd hs.ne'))

theorem normalize_parts {p : Screen × ℝ} (h : p.1.PosDef) (hs : 0 < p.2) :
    0 < (normalize p).2.2 ∧ (normalize p).2.1.PosDef ∧ (normalize p).2.1.det = 1 ∧
      (normalize p).1 = (normalize p).2.2^2 • (normalize p).2.1 := by
  have ha := area_pos h.det_pos
  refine ⟨div_pos ha hs,h.smul (inv_pos.mpr (pow_pos ha _)),det_conformal h.det_pos,?_⟩
  simp only [normalize,conformal,div_pow,smul_smul]
  congr 1
  field_simp

end Vacuum.Flow.Optical
