module

public import Vacuum.Cap.InitialLaws

/-! Normal transport of the outgoing fields. The shear equation has
no curvature term. Its unperturbed linear forcing is the incoming
trace-free shear, which has now been estimated by Codazzi. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Complex Spherical Calc Round Filter
open scoped ComplexConjugate

variable {M : Lorentz} {E : Tetrad} {x : Vec}

theorem outgoing_pair_diff (h : OpticalAt M E x) :
    DifferentiableAt ℝ (outgoingPair M E) x := by
  have he : outgoingPair M E = fun y => conj (shapeScalar M E 1 y) := by
    funext y
    simp [outgoingPair,scalarL_eq]
  rw [he]
  exact cnj_diff (h.scalar_diff 1)

theorem outgoing_shape_law (h : OpticalAt M E x) (hv : M.IsVacuum) (hn : E 0 x = axis 0) :
    rate 1 (Cbar M E) x =
      -conj (connectionField M E .Bbar x) * Cbar M E x -
      conj (Bm M E x) * connectionField M E .Cm x - rho x * conj (Bm M E x) := by
  have he : Cbar M E = fun y => conj (shapeShear M E 1 y) := by
    funext y
    simp [shearL_eq]
  have hd : normal (Cbar M E) x = conj (D (E 0 x) (shapeShear M E 1) x) := by
    rw [he,normal,D_cnj (h.shear_diff 1),hn]
  have hp : connectionField M E .Cm x = onM M E x Coefficients.C - rho x := rfl
  rw [rate,hd,N_outgoing_shear h hv,trace_entry h,scalarL_eq,shearL_eq,hp]
  simp only [map_sub,map_mul,map_neg,starRingEnd_self_apply,rho,conj_ofReal]
  ring

theorem outgoing_scalar_law (h : OpticalAt M E x) (hv : M.IsVacuum) (hn : E 0 x = axis 0) :
    rate 1 (outgoingPair M E) x =
      W M E x 2 - conj (connectionField M E .Bbar x) * connectionField M E .Cm x -
      Bm M E x * Cbar M E x - rho x * conj (connectionField M E .Bbar x) := by
  have he : outgoingPair M E = fun y => conj (shapeScalar M E 1 y) := by
    funext y
    simp [scalarL_eq,outgoingPair]
  have hd : normal (outgoingPair M E) x = conj (D (E 0 x) (shapeScalar M E 1) x) := by
    rw [he,normal,D_cnj (h.scalar_diff 1),hn]
  have hp : connectionField M E .Cm x = onM M E x Coefficients.C - rho x := rfl
  rw [rate,hd,N_outgoing h hv,trace_entry h,scalarL_eq,shearL_eq,hp]
  simp only [map_sub,map_mul,starRingEnd_self_apply,rho,conj_ofReal,outgoingPair]
  ring

namespace Face

variable {P : Face}

def traceProduct (P : Face) (j : Entry) :=
  change (fun y => conj (connectionField P.M P.E .Bbar y))
    (fun y => conj (connectionField P.N P.F .Bbar y))
    (connectionField P.M P.E j) (connectionField P.N P.F j)

def shearProduct (P : Face) :=
  change (fun y => conj (Bm P.M P.E y)) (fun y => conj (Bm P.N P.F y))
    (connectionField P.M P.E .Cm) (connectionField P.N P.F .Cm)

theorem Germ.shape_law (h : P.Germ x) :
    rate 1 P.outgoing x =
      -P.traceProduct .Cbar x - P.shearProduct x - rho x * conj (P.incoming x) := by
  rw [outgoing,rate_sub h.left.Cbar_diff h.right.Cbar_diff,
    outgoing_shape_law h.left h.vacuum_left h.N_left,
    outgoing_shape_law h.right h.vacuum_right h.N_right]
  have he (M : Lorentz) (E : Tetrad) : connectionField M E .Cbar = Cbar M E := rfl
  simp only [traceProduct,shearProduct,change,incoming,Pi.sub_apply,map_sub,he]
  ring

theorem Germ.scalar_law (h : P.Germ x) :
    rate 1 P.traceL x =
      P.wave 2 x - P.traceProduct .Cm x -
        change (Bm P.M P.E) (Bm P.N P.F) (Cbar P.M P.E) (Cbar P.N P.F) x -
        rho x * conj (P.traceN x) := by
  have ht : P.traceN x = P.entry .Bbar x := by
    change ↑(trN P.M P.E x)/2 - (↑(trN P.N P.F x)/2 : ℂ) =
      (onBarM P.M P.E x Coefficients.B + rho x) - (onBarM P.N P.F x Coefficients.B + rho x)
    rw [h.left.Bbar_entry,h.right.Bbar_entry,add_sub_add_right_eq_sub]
  rw [traceL,ht,rate_sub (outgoing_pair_diff h.left) (outgoing_pair_diff h.right),
    outgoing_scalar_law h.left h.vacuum_left h.N_left,
    outgoing_scalar_law h.right h.vacuum_right h.N_right]
  simp only [traceProduct,change,wave,entry,Pi.sub_apply,map_sub]
  ring

end Face

end Vacuum.Cap.Comparison
