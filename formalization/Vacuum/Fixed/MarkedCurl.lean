module

public import Vacuum.Fixed.Relabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The physical curls in the marked chart

The orientation-preserving change of height transports each curl
by composition. The azimuthal shift cancels from the two fluxes.
No mean-zero condition on either transported scalar is assumed.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Vacuum.Fixed.Zonal

namespace Relabel
variable {r : Relabel} {g : Profile} {z : Twist} {p : Drift}

/-- The only equivariance required for scalar projections. -/
def Equivariant (r : Relabel) := Reflects (-1) r.F

namespace Regular
variable (h : r.Regular)
include h

theorem curl {a c : ℝ → ℝ} (k : Curl g.w a c) :
    Curl (r.sky g).area (a ∘ r.F) (c ∘ r.F) := by
  intro t ht
  rw [h.density _ t ht]
  convert (k _ (h.open_maps ht)).comp t (h.derivative t ht) using 1
  dsimp only [Function.comp]
  ring

theorem divS (hg : g.Regular) (hz : z.Regular) (p : Drift) :
    Curl (r.sky g).area (fun t => (r.sky g).area t * (r.sky g).mixed (r.field z p) t)
      (g.D z ∘ r.F) := by
  intro t ht
  exact (h.curl (hg.div_flux hz) _ ht).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hx => h.flux g z p _ hx)

theorem curls (hg : g.Regular) (hz : z.Regular) (hp : p.Regular) :
    (r.sky g).Curls (r.field z p) (g.A z ∘ r.F) (g.B z ∘ r.F) := by
  refine ⟨h.positive g,h.metric hg,h.vector hz hp,?_,⟨g.D z ∘ r.F,h.divS hg hz p,?_⟩,
    (hg.a_cont hz).comp h.cont h.maps,(hg.b_cont hz).comp h.cont h.maps⟩
  · rw [dual]
    exact h.curl (hg.first hz)
  have hd : Curl g.w (g.D z) (g.B z) := by
    intro t ht
    exact (hg.second hz t ht).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hx => (g.divergence z hx).symm)
  exact h.curl hd

theorem invariant {f : ℝ → ℝ} (hr : r.Equivariant) (hf : Invariant f) :
    Invariant (f ∘ r.F) := by
  intro t ht
  rw [Function.comp_apply,Function.comp_apply,hr t ht,neg_one_mul]
  exact hf _ (abs_le.mpr (h.maps (abs_le.mp ht)))

theorem even (hg : g.Regular) (hz : z.Regular)
    (hr : r.Equivariant) (ig : g.Even) (iz : z.Odd) :
    Invariant (g.A z ∘ r.F) ∧ Invariant (g.B z ∘ r.F) := by
  obtain ⟨ha,hb⟩ := hg.even hz ig iz
  exact ⟨h.invariant hr ha,h.invariant hr hb⟩

/-- Every smooth old meridional field has an admissible marked
component. The second derivative of F is used here, only away from
the poles. -/
theorem pull_drift {v : Drift} (hv : v.Regular) (hj : DifferentiableOn ℝ r.j strip) :
    ∃ p : Drift, p.Regular ∧ ∀ t ∈ strip, r.j t * p.p t = v.p (r.F t) := by
  let p : Drift := ⟨fun t => v.p (r.F t) / r.j t,
    fun t => (v.p₁ (r.F t)*r.j t*r.j t - v.p (r.F t)*deriv r.j t) / (r.j t)^2⟩
  refine ⟨p,?_,fun t ht => mul_div_cancel₀ _ (h.orient t ht).ne'⟩
  intro t ht
  have hm := ((hj t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  exact ((hv _ (h.open_maps ht)).comp t (h.derivative t ht)).fun_div hm (h.orient t ht).ne'

end Regular
end Relabel
end Vacuum.Fixed.Zonal
