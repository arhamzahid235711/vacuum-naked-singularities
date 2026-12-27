module

public import Vacuum.Fixed.ConformalCurl
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axial tensors in a chart with a mixed angular metric

Write the metric as E dt² + 2H dt da + G da². All components
are independent of azimuth a. The first curl sees the a component
of the metric dual. In the second curl the divergence sees the
flux of Sᵗ_a multiplied by the area density.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vacuum.Fixed.Zonal

structure Sky where
  E : ℝ → ℝ
  H : ℝ → ℝ
  G : ℝ → ℝ
  H₁ : ℝ → ℝ
  G₁ : ℝ → ℝ

structure Axial where
  P : ℝ → ℝ
  b : ℝ → ℝ
  P₁ : ℝ → ℝ
  b₁ : ℝ → ℝ

namespace Sky
variable (q : Sky) (X : Axial)

def det (t : ℝ) := q.E t * q.G t - (q.H t)^2
def area (t : ℝ) := √(q.det t)
def dual (t : ℝ) := q.H t * X.P t + q.G t * X.b t

def lieMixed (t : ℝ) := X.P t * q.H₁ t + q.H t * X.P₁ t + q.G t * X.b₁ t
def lieAz (t : ℝ) := X.P t * q.G₁ t

/-- The raised mixed component. -/
def mixed (t : ℝ) :=
  (q.G t*q.lieMixed X t - q.H t*q.lieAz X t)/q.det t

/-- The trace adjustment drops out for every value of div X. -/
theorem trace_free (t r : ℝ) :
    (q.G t*(q.lieMixed X t - r*q.H t) -
     q.H t*(q.lieAz X t - r*q.G t))/q.det t = q.mixed X t := by
  unfold mixed
  ring

/-- In the a component of the divergence, the lower-index
connection term Γʲ_{ia} Sⁱ_j vanishes for symmetric S.
Here Y, Z and T are S_{tt}, S_{ta}, S_{aa}. -/
theorem connection_cancels (t Y Z T : ℝ) :
    let gt := q.G t / q.det t
    let gh := -q.H t / q.det t
    let ga := q.E t / q.det t
    let Γtta := gh*q.G₁ t/2
    let Γata := ga*q.G₁ t/2
    let Γtaa := -gt*q.G₁ t/2
    let Γaaa := -gh*q.G₁ t/2
    Γtta*(gt*Y+gh*Z) + Γata*(gt*Z+gh*T) +
      Γtaa*(gh*Y+ga*Z) + Γaaa*(gh*Z+ga*T) = 0 := by
  dsimp only
  ring

/-- The contracted upper-index connection is the logarithmic
derivative of the area density. E₁ denotes ∂t E here. -/
theorem contracted (t E₁ : ℝ) :
    let gt := q.G t / q.det t
    let gh := -q.H t / q.det t
    let ga := q.E t / q.det t
    let Γttt := gt*E₁/2 + gh*q.H₁ t
    let Γata := ga*q.G₁ t/2
    let Γtta := gh*q.G₁ t/2
    let Γaaa := -gh*q.G₁ t/2
    Γttt + Γata = (E₁*q.G t + q.E t*q.G₁ t - 2*q.H t*q.H₁ t)/(2*q.det t) ∧
      Γtta + Γaaa = 0 := by
  dsimp only
  constructor
  · rw [div_mul_eq_div_div]
    ring
  ring

/-- Direct differentiation of the area density. -/
theorem density_change {t E₁ : ℝ} (hd : 0 < q.det t)
    (he : HasDerivAt q.E E₁ t) (hh : HasDerivAt q.H (q.H₁ t) t)
    (hg : HasDerivAt q.G (q.G₁ t) t) :
    HasDerivAt q.area (q.area t *
      ((E₁*q.G t + q.E t*q.G₁ t - 2*q.H t*q.H₁ t)/(2*q.det t))) t := by
  have he' : HasDerivAt q.det (E₁*q.G t + q.E t*q.G₁ t - 2*q.H t*q.H₁ t) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using!
      (he.fun_mul hg).fun_sub (hh.fun_pow 2)
  have hp : 0 < q.area t := Real.sqrt_pos.mpr hd
  have hs : (q.area t)^2 = q.det t := Real.sq_sqrt hd.le
  convert he'.sqrt hd.ne' using 1
  · rfl
  change _ = _ / (2*q.area t)
  rw [← hs]
  field_simp

theorem divergence_flux {t E₁ m : ℝ} (hd : 0 < q.det t)
    (he : HasDerivAt q.E E₁ t) (hh : HasDerivAt q.H (q.H₁ t) t)
    (hg : HasDerivAt q.G (q.G₁ t) t) (hm : HasDerivAt (q.mixed X) m t) :
    HasDerivAt (fun x => q.area x*q.mixed X x) (q.area t *
      (m + ((E₁*q.G t + q.E t*q.G₁ t - 2*q.H t*q.H₁ t)/(2*q.det t))*q.mixed X t)) t := by
  convert (q.density_change hd he hh hg).fun_mul hm using 1
  ring

/-- The two continuous scalar curls and their differential equations
in the open meridian. D is the a component of the divergence. -/
structure Curls (A B : ℝ → ℝ) : Prop where
  positive : ∀ t ∈ strip, 0 < q.G t ∧ 0 < q.det t
  metric : ∀ t ∈ strip, HasDerivAt q.H (q.H₁ t) t ∧ HasDerivAt q.G (q.G₁ t) t
  field : ∀ t ∈ strip, HasDerivAt X.P (X.P₁ t) t ∧ HasDerivAt X.b (X.b₁ t) t
  first : Curl q.area (q.dual X) A
  second : ∃ D, Curl q.area (fun t => q.area t * q.mixed X t) D ∧ Curl q.area D B
  first_cont : ContinuousOn A heights
  second_cont : ContinuousOn B heights

namespace Curls
variable {q : Sky} {X : Axial} {A B A' B' : ℝ → ℝ}

theorem density (h : Curls q X A B) (t : ℝ) (ht : t ∈ strip) : 0 < q.area t :=
  Real.sqrt_pos.mpr (h.positive _ ht).2

theorem unique (h : Curls q X A B) (k : Curls q X A' B') :
    EqOn A A' heights ∧ EqOn B B' heights := by
  refine ⟨h.first.unique k.first h.density h.first_cont k.first_cont,?_⟩
  obtain ⟨D,hf,hb⟩ := h.second
  obtain ⟨D',kf,kb⟩ := k.second
  have hd : EqOn D D' strip :=
    fun t ht => mul_left_cancel₀ (h.density t ht).ne' ((hf t ht).unique (kf t ht))
  apply Curl.unique hb _ h.density h.second_cont k.second_cont
  intro t ht
  exact (kb _ ht).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hx => hd hx)

end Curls
end Sky
end Vacuum.Fixed.Zonal
