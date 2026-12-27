module

public import Vacuum.Global.EndpointJet

/-!
# Local logarithms with moving base point

Both inverse identities hold in open neighborhoods of the diagonal
and the zero section. No claim is needed that arbitrary geodesics
between nearby events remain inside such a neighborhood.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.CoordinateData.Fan

variable {D : CoordinateData} {p : R4} (G : D.Fan p)

theorem ends_regular : ContDiffAt ℝ 3 G.ends (p,0) :=
  contDiffAt_fst.prodMk G.exp_regular

theorem ends_zero : G.ends (p,0) = (p,p) :=
  Prod.ext rfl G.exp_rest.self_of_nhds

def solve : Phase → Phase := G.ends_regular.localInverse G.ends_deriv (by norm_num)

theorem solve_center : G.solve (p,p) = (p,0) := by
  simpa only [solve,G.ends_zero] using
    G.ends_regular.localInverse_apply_image G.ends_deriv (by norm_num)

theorem solve_regular : ContDiffAt ℝ 3 G.solve (p,p) := by
  simpa only [solve,G.ends_zero] using G.ends_regular.to_localInverse G.ends_deriv (by norm_num)

theorem ends_solve : ∀ᶠ y in 𝓝 (p,p), G.ends (G.solve y) = y := by
  have h := (G.ends_regular.hasStrictFDerivAt G.ends_deriv (by norm_num)).eventually_right_inverse
  rw [G.ends_zero] at h
  exact h

theorem solve_ends : ∀ᶠ z in 𝓝 (p,(0:R4)), G.solve (G.ends z) = z :=
  (G.ends_regular.hasStrictFDerivAt G.ends_deriv (by norm_num)).eventually_left_inverse

def log (y : Phase) : R4 := (G.solve y).2

theorem log_center : G.log (p,p) = 0 := congrArg Prod.snd G.solve_center

theorem log_regular : ContDiffAt ℝ 3 G.log (p,p) := G.solve_regular.snd

theorem log_exp : ∀ᶠ z in 𝓝 (p,(0:R4)), G.log (z.1,G.exp z) = z.2 := by
  filter_upwards [G.solve_ends] with z hz
  exact congrArg Prod.snd hz

theorem solve_eq : ∀ᶠ y in 𝓝 (p,p), G.solve y = (y.1,G.log y) := by
  filter_upwards [G.ends_solve] with y hy
  have h := congrArg Prod.fst hy
  exact Prod.ext h rfl

theorem exp_log : ∀ᶠ y in 𝓝 (p,p), G.exp (y.1,G.log y) = y.2 := by
  filter_upwards [G.ends_solve,G.solve_eq] with y hy h
  rw [← h]
  exact congrArg Prod.snd hy

def arc (y : Phase) (s : ℝ) : Phase := G.flow (s,y.1,G.log y)

theorem near_arc :
    ∀ᶠ y in 𝓝 (p,p), D.Radial G.flow (y.1,G.log y) ∧ (G.arc y 1).1 = y.2 := by
  have ht : Tendsto G.solve (𝓝 (p,p)) (𝓝 (p,(0:R4))) :=
    G.solve_center ▸ G.solve_regular.continuousAt.tendsto
  filter_upwards [ht.eventually G.near,G.solve_eq,G.exp_log] with y hr h he
  exact ⟨h ▸ hr,he⟩

theorem arc_rest {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) : G.arc (p,p) t = (p,0) := by
  rw [arc,G.log_center]
  exact G.near.self_of_nhds.rest ht

theorem arc_regular {t : ℝ} (ht : t ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ 3 (fun q : ℝ × Phase => G.arc q.2 q.1) (t,p,p) := by
  let H (q : ℝ × Phase) := (q.1,q.2.1,G.log q.2)
  have hH : ContDiffAt ℝ 3 H (t,p,p) := contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (G.log_regular.comp (f := Prod.snd) (t,p,p) contDiffAt_snd))
  have h₀ : H (t,p,p) = (t,p,0) := by simp only [H,G.log_center]
  exact (show ContDiffAt ℝ 3 G.flow (H (t,p,p)) from h₀.symm ▸
    G.near.self_of_nhds.regular t ht).comp _ hH

end Vacuum.Global.CoordinateData.Fan
