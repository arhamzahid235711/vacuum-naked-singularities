module

public import Vacuum.Cap.SheetCost
public import Vacuum.Geometry.AnnularGauss

/-! Positive truncations require no trace of the uncorrected second
curvature. Their signed difference current is continuously
differentiable up to both moving cuts. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter Set MeasureTheory
open scoped ContDiff

variable {x : Vec} {n : ℕ} {P Q : Face} {a b : ℝ}

theorem weight_regular (hx : x ∈ Calc.patch) (hu : x 0 ≠ 0) (C : Cutoff) (i : Slot) :
    ContDiffAt ℝ 1 (fun y => C.weights (coord 0) (coord 1) y i) x := by
  have hr := ratio_reg (n:=1) hx
  have hp := mag_reg (n:=1) (4/3) hx hu
  have hs := mag_reg (n:=1) (-(1/2)) hx hu
  have hh : ContDiffAt ℝ 1 (fun y => H (signedRatio y)) x :=
    contDiffAt_const.sub ((hr.mul hs).div_const _)
  have hc := (C.smooth.contDiffAt (x:=signedRatio x)).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  have hd : ContDiffAt ℝ 1 (fun y => C.increment (signedRatio y)) x :=
    (contDiffAt_const.mul (hc.comp x hr)).mul hp
  have hs₂ := hr.pow 2
  refine ((coord 1).contDiff.contDiffAt.mul (hh.mul ?_))
  change ContDiffAt ℝ 1 (fun y => conformal (signedRatio y) 1
    (C.increment (signedRatio y)) i) x
  fin_cases i
  · exact hs₂.add hd
  · exact (contDiffAt_const.mul hs₂).add contDiffAt_const
  · exact hs₂.add contDiffAt_const
  · exact contDiffAt_const

structure Multiplier where
  val : Vec → ℝ
  regular : ∀ x, x ∈ Calc.patch → x 0 ≠ 0 → ContDiffAt ℝ 1 val x
  transfer : ∀ x, val (changeChart x) = val x
  range : ∀ x, Annular x → val x ∈ Icc 0 2

def unweighted : Multiplier := ⟨fun _ => 1,fun _ _ _ => contDiffAt_const,fun _ => rfl,
  fun _ _ => ⟨zero_le_one,by norm_num⟩⟩

namespace Face

def flux (P : Face) (C : Cutoff) :=
  current P.M P.N P.E P.F (coord 0) (coord 1) C

theorem flux_reg (h : Reserve P.M P.E n x) (g : Reserve P.N P.F n x) (hu : x 0 ≠ 0)
    (C : Cutoff) : ContDiffAt ℝ 1 (P.flux C) x := by
  have hw : ContDiffAt ℝ 1 (W P.M P.E - W P.N P.F) x :=
    (h.W_reg.sub g.W_reg).of_le (by exact_mod_cast (show 1 ≤ n+1 by omega))
  have hp : ContDiffAt ℝ 1 (correction P.M P.E - correction P.N P.F) x :=
    (h.P_reg.sub g.P_reg).of_le (by exact_mod_cast (show 1 ≤ n+1 by omega))
  unfold flux current Spin.weighted
  apply ContDiffAt.sum
  intro i _
  refine (weight_regular h.patch_mem hu C i).smul (pair_regular
    (contDiffAt_pi.mp hw i.castSucc) ?_ (fun j => (h.regular j).of_le (by norm_num)))
  exact (contDiffAt_pi.mp hw i.succ).sub (by
    by_cases hi : i = 1
    · simp only [hi,↓reduceIte]
      exact hp
    · simp only [hi,↓reduceIte]
      exact contDiffAt_const)

def measured (P : Face) (C : Cutoff) (A : Multiplier) (x : Vec) := A.val x • P.flux C x

theorem measured_reg (h : Reserve P.M P.E n x) (g : Reserve P.N P.F n x) (hu : x 0 ≠ 0)
    (C : Cutoff) (A : Multiplier) : ContDiffAt ℝ 1 (P.measured C A) x :=
  (A.regular x h.patch_mem hu).smul (flux_reg h g hu C)

theorem wedge_flux (ha : 0 < a) (hab : a ≤ b)
    (h : SmoothPiece P.M P.E n (window a b))
    (g : SmoothPiece P.N P.F n (window a b)) (C : Cutoff) (A : Multiplier) :
    Wedge.ratio.Regular P.M (P.measured C A) (base a) (top b) := by
  have hf (x : Vec) (hx : x ∈ window a b) : ContDiffAt ℝ 1 (P.measured C A) x := by
    apply measured_reg (h.reserve hx) (g.reserve hx) _ C A
    intro he
    have ht := ha.trans_le (window_iff.mp hx).2.1.1
    simp [he] at ht
  refine ⟨window_range hab,.inr ha.le,h.domain,
    fun x hx => (hf x hx).continuousAt.continuousWithinAt,
    fun x hx _ => (hf x hx).differentiableAt one_ne_zero,?_⟩
  have hd : ContinuousOn (P.M.divergence (P.measured C A)) (window a b) :=
    fun x hx => (Lorentz.div_cont (h.domain hx) (hf x hx)).continuousWithinAt
  apply (P.M.physical_integrable h.compact.measurableSet h.domain).mpr
  exact ((P.M.volumeContinuous h.domain).mul hd).integrableOn_compact h.compact

structure OnOverlap (P Q : Face) (x : Vec) : Prop where
  primary : Covered P.M Q.M P.E Q.E 0 x
  secondary : Covered P.N Q.N P.F Q.F 0 x

theorem OnOverlap.germ (h : P.OnOverlap Q x) : ∀ᶠ y in nhds x, P.OnOverlap Q y := by
  filter_upwards [h.primary.germ,h.secondary.germ] with y hy hz
  exact ⟨hy,hz⟩

theorem OnOverlap.wave (h : P.OnOverlap Q x) (i : Fin 5) :
    Q.wave i (changeChart x) = dyadPhase (changePhase x) i * P.wave i x := by
  have hp := h.primary
  have hq := h.secondary
  change W _ _ _ _ - W _ _ _ _ = _ * (W _ _ _ _ - W _ _ _ _)
  rw [hp.overlap.dyad_W hp.vacuum (chart_smooth hp.point 3),
    hq.overlap.dyad_W hq.vacuum (chart_smooth hq.point 3),mul_sub]

open scoped ComplexConjugate

def second (P : Face) :=
  right (W P.M P.E - W P.N P.F) (correction P.M P.E - correction P.N P.F)

theorem OnOverlap.second_transfer (h : P.OnOverlap Q x) (i : Slot) :
    Q.second i (changeChart x) = conj (changePhase x) * dyadPhase (changePhase x) i.castSucc *
      P.second i x := by
  have hs := h.primary.overlap.correction
  have ht := h.secondary.overlap.correction
  have hr : conj (changePhase x) * dyadPhase (changePhase x) i.castSucc =
      dyadPhase (changePhase x) i.succ := by
    rw [dyadPhase_succ (changePhase_norm h.primary.point)]
  change Q.wave i.succ (changeChart x) - (if i = 1 then
      (correction Q.M Q.E - correction Q.N Q.F) (changeChart x) else 0) = _ *
      (P.wave i.succ x - if i = 1 then (correction P.M P.E - correction P.N P.F) x else 0)
  rw [hr,h.wave,Pi.sub_apply,hs,ht,Pi.sub_apply,mul_sub]
  by_cases hi : i=1
  · simp [hi,dyadPhase]
  · simp [hi]

theorem OnOverlap.transfer (h : P.OnOverlap Q x) (C : Cutoff) :
    Q.flux C (changeChart x) = D (P.flux C x) changeChart x := by
  have hq := changePhase_norm h.primary.point
  have hk : C.weights (coord 0) (coord 1) (changeChart x) =
      C.weights (coord 0) (coord 1) x := by
    change (fun i => changeChart x 1 * C.F (changeChart x 0 / changeChart x 1) i) = _
    rw [change_u,change_v]
    rfl
  unfold flux current Spin.weighted
  rw [D,hk,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  apply congrArg fun z => C.weights (coord 0) (coord 1) x i • z
  exact h.primary.overlap.pair_current (dyadPhase_norm hq (i:=i.castSucc))
    (h.wave i.castSucc) (h.second_transfer i)

theorem OnOverlap.measured_transfer (h : P.OnOverlap Q x) (C : Cutoff) (A : Multiplier) :
    Q.measured C A (changeChart x) = D (P.measured C A x) changeChart x := by
  rw [measured,measured,A.transfer,h.transfer,D,D,map_smul]

end Face

end Vacuum.Cap.Comparison
