module

public import Vacuum.Geometry.ConformalJet
public import Vacuum.Geometry.PolarBracket
import Mathlib.Tactic.Ring

/-! The product and chain rules for the two optical clocks. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin

/-- Values of the model null frame on scalars u and v. -/
structure ClocksAt (E : Tetrad) (u v : Vec → ℝ) (x : Vec) : Prop where
  du : DifferentiableAt ℝ u x
  dv : DifferentiableAt ℝ v x
  N_u : D (E 0 x) u x = 1
  N_v : D (E 0 x) v x = 0
  L_u : D (E 1 x) u x = 0
  L_v : D (E 1 x) v x = 1
  e₁_u : D (E 2 x) u x = 0
  e₁_v : D (E 2 x) v x = 0
  e₂_u : D (E 3 x) u x = 0
  e₂_v : D (E 3 x) v x = 0

def conformalField (u v d : Vec → ℝ) (x : Vec) : Weights :=
  conformal (u x) (v x) (d x)

def AngularFree (E : Tetrad) (f : Vec → ℝ) (x : Vec) : Prop :=
  D (E 2 x) f x = 0 ∧ D (E 3 x) f x = 0

variable {M : Lorentz} {E : Tetrad} {x : Vec} {u v d c : Vec → ℝ}

theorem square_real_diff (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => u y ^ 2) x := by
  simp only [pow_two]
  exact hu.fun_mul hu

theorem D_square_real (hu : DifferentiableAt ℝ u x) (a : Vec) :
    D a (fun y => u y ^ 2) x = 2 * u x * D a u x := by
  simp only [pow_two]
  rw [D_product hu hu]
  ring

theorem conformal_diff (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hd : DifferentiableAt ℝ d x) (i : Slot) :
    DifferentiableAt ℝ (fun y => conformalField u v d y i) x := by
  have hu' := square_real_diff hu
  have hv' := square_real_diff hv
  fin_cases i
  · exact hu'.fun_add hd
  · exact ((differentiableAt_const 2).fun_mul hu').fun_add hv'
  · exact hu'.fun_add ((differentiableAt_const 2).fun_mul hv')
  · exact hv'

theorem ClocksAt.conformal_jet (h : ClocksAt E u v x)
    (hd : DifferentiableAt ℝ d x) (ha : AngularFree E d x) :
    jet E (conformalField u v d) x =
      conformalJet (u x) (v x) (d x) (D (E 1 x) d x) (D (E 0 x) d x) := by
  have hu := square_real_diff h.du
  have hv := square_real_diff h.dv
  have hz : DifferentiableAt ℝ (fun _ : Vec => (2:ℝ)) x := differentiableAt_const _
  funext i
  fin_cases i <;>
    simp [jet,conformalField,conformal,conformalJet,D_add _ hu hd,
      D_add _ (hz.fun_mul hu) hv,D_add _ hu (hz.fun_mul hv),D_product hz hu,D_product hz hv,
      D_square_real h.du,D_square_real h.dv,h.L_u,h.L_v,h.N_u,h.N_v,h.e₁_u,h.e₁_v,
      h.e₂_u,h.e₂_v,ha.1,ha.2] <;> ring

theorem rescale_jet {k : Vec → Weights} (hc : DifferentiableAt ℝ c x)
    (ha : AngularFree E c x) (hk : ∀ i, DifferentiableAt ℝ (fun y => k y i) x) :
    jet E (fun y i => c y * k y i) x =
      fun i => (jet E k x i).rescale (c x) (D (E 1 x) c x) (D (E 0 x) c x) := by
  funext i
  simp only [jet,WeightJet.rescale,D_product hc (hk i),ha.1,ha.2,zero_mul,zero_add]
  rw [add_comm,add_comm (D (E 0 x) c x * k x i)]

/-- Exact production for a polar system, allowing arbitrary real and
complex fields solving the linear model equations. -/
theorem PolarAt.weighted_model {U : Polar} (h : PolarAt M E x U)
    {k : Vec → Weights} {Y : Vec → Pack}
    (hk : ∀ i, DifferentiableAt ℝ (fun y => k y i) x)
    (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hl : ∀ i, principalL E (left Y i) (right Y 0 i) x =
      U.Lrow i (Y x i.castSucc) (Y x i.succ))
    (hn : ∀ i, principalN E (left Y i) (right Y 0 i) x =
      U.Nrow i (Y x i.castSucc) (Y x i.succ)) :
    M.divergence (weighted E k Y 0) x = modelBulk (jet E k x) U (Y x) 0 := by
  have hd : DifferentiableAt ℝ (0 : Vec → ℂ) x := differentiableAt_const _
  rw [h.weighted_divergence hk hy hd U _ _ hl hn]
  simp [residualBulk,secondSlot,pairError,h.frame_zero,work]

/-- Vanishing of the unmodified model divergence on a punctured polar chart. -/
theorem PolarAt.conformal_conservation {U : Polar} (h : PolarAt M E x U)
    (hclock : ClocksAt E u v x) (hr : (v x-u x)*U.ρ=1) {Y : Vec → Pack}
    (hy : ∀ i, DifferentiableAt ℝ (fun y => Y y i) x)
    (hl : ∀ i, principalL E (left Y i) (right Y 0 i) x =
      U.Lrow i (Y x i.castSucc) (Y x i.succ))
    (hn : ∀ i, principalN E (left Y i) (right Y 0 i) x =
      U.Nrow i (Y x i.castSucc) (Y x i.succ)) :
    M.divergence (weighted E (conformalField u v (fun _ => 0)) Y 0) x = 0 := by
  have hd : DifferentiableAt ℝ (fun _ : Vec => (0:ℝ)) x := differentiableAt_const _
  have ha : AngularFree E (fun _ => 0) x := by simp [AngularFree]
  rw [h.weighted_model (conformal_diff hclock.du hclock.dv hd) hy hl hn,
    hclock.conformal_jet hd ha,D_const,D_const,unmodified_bulk _ _ U hr]

end Vacuum.Geometry.Spin
