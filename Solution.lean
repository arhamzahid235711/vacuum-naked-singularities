module

public import Vacuum.Analysis.SignedStrip
public import Vacuum.Geometry.WeakCurvature

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases

/-!
# Extreme Weyl transport and a vacuum junction criterion

Two local results in four-dimensional Lorentzian geometry. The first
deduces a mixed curvature estimate from geometric data on a punctured
strip. The second derives a distributional junction from convergence
of metrics, first derivatives and control of curvature about moving
cuts. They are independent implications. No existence, comparison of
spacetimes, global completeness or instability theorem is claimed.

The public definitions agree with the standalone statement. Explicit
conversions below connect them to the proofs in the library.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Real MeasureTheory InnerProductSpace

namespace Marked

namespace Geometry

/-- A coordinate tangent vector in spacetime. -/
abbrev Vec := Fin 4 → ℝ

/-- A real linear functional on spacetime. -/
abbrev Covec := Vec →L[ℝ] ℝ

/-- A real bilinear form on spacetime. -/
abbrev Bilinear := Vec →L[ℝ] Covec

/-- Coordinate basis vector. -/
def axis (i : Fin 4) : Vec := Pi.single i 1

/-- Coordinate functional. -/
def coord (i : Fin 4) : Covec := ContinuousLinearMap.proj i

/-- Diagonal entry of the flat form in signature (−,+,+,+). -/
def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

/-- Flat metric of index one. -/
def minkowski : Bilinear :=
  ∑ i, sign i • (coord i).smulRight (coord i)

/-- A C² Lorentz metric on an open chart. The pointwise isometry fixes the signature. -/
structure Lorentz where
  domain : Set Vec
  isOpen : IsOpen domain
  g : Vec → Bilinear
  regular : ∀ x ∈ domain, ContDiffAt ℝ 2 g x
  tetrad : ∀ x ∈ domain, ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, g x (E a) (E b) = minkowski a b

/-- Real matrices in two angular directions. -/
abbrev Screen := Matrix (Fin 2) (Fin 2) ℝ

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Directional derivative in real coordinates. -/
def D (a : P) (f : P → V) (x : P) : V := fderiv ℝ f x a

namespace Lorentz

variable (M : Lorentz)

/-- Inverse to the metric map on its nondegenerate domain. -/
def sharp (x : Vec) : Covec →L[ℝ] Vec := (M.g x).inverse

/-- A vector-valued bilinear form. -/
abbrev Coeff := Vec →L[ℝ] Vec →L[ℝ] Vec

/-- A covariant tensor with three slots. -/
abbrev Tri := Vec →L[ℝ] Bilinear

/-- Transpose of a bilinear form. -/
def swapLast : Bilinear →L[ℝ] Bilinear :=
  (ContinuousLinearMap.flipₗᵢ ℝ Vec Vec ℝ).toContinuousLinearEquiv.toContinuousLinearMap

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

/-- Permutation of the first two slots. -/
def swapFirst : Tri →L[ℝ] Tri :=
  (ContinuousLinearMap.flipₗᵢ ℝ Vec Vec Covec).toContinuousLinearEquiv.toContinuousLinearMap

/-- Christoffel symbols of the first kind, by the Koszul formula. -/
def lowered (x : Vec) : Tri :=
  let d := fderiv ℝ M.g x
  (1/2 : ℝ) • (d + swapFirst d - swapLast.comp (swapFirst d))

/-- Christoffel symbols with one index raised. -/
def Γ (x : Vec) : Coeff :=
  (ContinuousLinearMap.compL ℝ Vec Covec Vec (M.sharp x)).comp (M.lowered x)

/-- Covariant derivative along a map, in the parameter direction a. -/
def cov (σ : P → Vec) (a : P) (Y : P → Vec) (p : P) : Vec :=
  D a Y p + M.Γ (σ p) (D a σ p) (Y p)

/-- Riemann operator, with the derivative in a first. -/
def R (x a b c : Vec) : Vec :=
  D a M.Γ x b c - D b M.Γ x a c +
    M.Γ x a (M.Γ x b c) - M.Γ x b (M.Γ x a c)

/-- Lowered curvature, pairing the output against the third vector. -/
def rm (x a b c d : Vec) : ℝ := M.g x (M.R x a b d) c

/-- Coordinate trace over the output and the first input of R. -/
def ric (x b c : Vec) : ℝ := ∑ i, M.R x (axis i) b c i

/-- The Ricci tensor vanishes throughout the chart. -/
def IsVacuum : Prop := ∀ x ∈ M.domain, ∀ b c, M.ric x b c = 0

/-- Matrix of the restricted metric in two screen directions. -/
def gram (x : Vec) (J : Fin 2 → Vec) : Screen := fun i j => M.g x (J i) (J j)

/-- A nonzero null vector with a regular orthogonal screen at a chart point. -/
structure IsScreen (x K : Vec) (J : Fin 2 → Vec) : Prop where
  at_point : x ∈ M.domain
  nz : K ≠ 0
  null : M.g x K K = 0
  orth : ∀ i, M.g x (J i) K = 0
  regular : (M.gram x J).det ≠ 0

/-- A conjugate null vector orthogonal to the same screen and normalized to pairing −2. -/
structure IsPartner (x K N : Vec) (J : Fin 2 → Vec) : Prop where
  paired : M.g x K N = -2
  null : M.g x N N = 0
  orth : ∀ i, M.g x (J i) N = 0

end Lorentz

namespace Spin

/-- Index of N, L, e₁, e₂, in that order. -/
abbrev Slot := Fin 4

/-- Index of NL, Ne₁, Ne₂, Le₁, Le₂, e₁e₂, in that order. -/
abbrev Blade := Fin 6

/-- Components of a real four-tensor in the frame. -/
abbrev Tensor := Slot → Slot → Slot → Slot → ℝ

/-- Five complex components of a vacuum curvature. -/
abbrev Pack := Fin 5 → ℂ

/-- First vector of a basis bivector. -/
def fstSlot : Blade → Slot := ![0,0,0,1,1,2]

/-- Second vector of a basis bivector. -/
def sndSlot : Blade → Slot := ![1,2,3,2,3,3]

/-- Curvature evaluated on two basis bivectors. -/
def blade (R : Tensor) (i j : Blade) : ℝ :=
  R (fstSlot i) (sndSlot i) (fstSlot j) (sndSlot j)

/-- Real-to-complex change of basis, with 2W₀ = R(m,N,m,N) and m = e₁ + i e₂. -/
def read (R : Tensor) : Pack :=
  ![⟨blade R 1 1, blade R 1 2⟩, ⟨blade R 0 1 / 2, blade R 0 2 / 2⟩,
    ⟨blade R 0 0 / 4, blade R 0 5 / 2⟩, ⟨-blade R 0 3 / 2, blade R 0 4 / 2⟩,
    ⟨blade R 3 3, -blade R 3 4⟩]

/-- Four real vector fields. -/
abbrev Tetrad := Slot → Vec → Vec

/-- The two spatial screen fields at a point. -/
def screenVectors (E : Tetrad) (x : Vec) : Fin 2 → Vec := ![E 2 x,E 3 x]

/-- Null pairing −2, orthogonality and unit screen Gram matrix. -/
structure NullAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop where
  screen : M.IsScreen x (E 0 x) (screenVectors E x)
  partner : M.IsPartner x (E 0 x) (E 1 x) (screenVectors E x)
  unit : M.gram x (screenVectors E x) = 1

/-- A differentiable frame normalized throughout a neighborhood. -/
structure FrameAt (M : Lorentz) (E : Tetrad) (x : Vec) : Prop where
  near : ∀ᶠ y in 𝓝 x, NullAt M E y
  diff : ∀ i, DifferentiableAt ℝ (E i) x

/-- The lowered Riemann tensor in the four frame directions. -/
def components (M : Lorentz) (E : Tetrad) (x : Vec) : Tensor := fun i j k l =>
  M.rm x (E i x) (E j x) (E k x) (E l x)

/-- Six independent entries of the null-frame connection along one real direction. -/
structure Coefficients where
  h : ℝ
  n₁ : ℝ
  n₂ : ℝ
  l₁ : ℝ
  l₂ : ℝ
  p : ℝ

namespace Coefficients

/-- Complex diagonal spin coefficient, including the screen rotation. -/
def A (c : Coefficients) : ℂ := ⟨c.h/2,-c.p/2⟩

/-- Complex spin coefficient of the derivative of N. -/
def B (c : Coefficients) : ℂ := ⟨c.n₁/2,c.n₂/2⟩

/-- Complex spin coefficient of the derivative of L. -/
def C (c : Coefficients) : ℂ := ⟨c.l₁/2,-c.l₂/2⟩

end Coefficients

/-- Frame matrix with last index lowered. -/
def connection (M : Lorentz) (E : Tetrad) (x u : Vec) (i j : Slot) : ℝ :=
  M.g x (M.cov id u (E i) x) (E j x)

/-- Independent connection components along u in the frame E. -/
def coeff (M : Lorentz) (E : Tetrad) (x u : Vec) : Coefficients :=
  let G := connection M E x u
  ⟨-G 0 1 / 2, G 0 2, G 0 3, G 1 2, G 1 3, G 2 3⟩

/-- The five complex curvature measurements of the chart metric. -/
def W (M : Lorentz) (E : Tetrad) (x : Vec) : Pack := read (components M E x)

/-- Directional derivative including the variation of the frame. -/
def dW (M : Lorentz) (E : Tetrad) (x u : Vec) : Pack := fun h =>
  D u (fun y => W M E y h) x

variable (M : Lorentz) (E : Tetrad) (x : Vec)
open Complex

/-- Evaluation along the complex screen vector by linear extension. -/
def onM (f : Coefficients → ℂ) : ℂ :=
  f (coeff M E x (E 2 x)) + I * f (coeff M E x (E 3 x))

/-- Derivative of a measured Weyl component along that vector. -/
def mW (i : Fin 5) : ℂ := dW M E x (E 2 x) i + I * dW M E x (E 3 x) i

end Spin

end Geometry

namespace Axial

/-- Ambient Euclidean space for the angular unit sphere. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- North pole. -/
def axis : Space := !₂[0,0,1]

/-- Height relative to the rotation axis. -/
def height (y : Space) := ⟪axis,y⟫_ℝ

/-- Squared radius of the parallel at height x. -/
def radius (x : ℝ) := 1 - x^2

/-- Infinitesimal axial rotation. -/
def turn : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
  { toFun := fun y => !₂[-y 1,y 0,0]
    map_add' := by
      intro y z
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := by
      intro c y
      ext i
      fin_cases i <;> simp }

/-- Meridional and rotational coefficients p, h, with two proposed height derivatives. -/
structure Jet where
  p : ℝ
  h : ℝ
  dp : ℝ
  dh : ℝ

/-- Angular velocity p grad x + h ∂φ. -/
def field (p h : ℝ) (y : Space) : Space :=
  p • (axis - height y • y) + h • turn y

/-- Evaluation of the axisymmetric model at y. -/
def Jet.velocity (J : Jet) (y : Space) := field J.p J.h y

/-- Ambient derivative formula from the proposed jet. The estimate only needs the pointwise jet. -/
def Jet.variation (J : Jet) (y v : Space) :=
  J.p • (-(height y • v + height v • y)) +
  (J.dp * height v) • (axis - height y • y) +
  (J.h • turn v + (J.dh * height v) • turn y)

/-- Single middle zero, strict polar signs, and an upper bound on the middle expansion. -/
structure Shape (J : Jet) (δ z x : ℝ) : Prop where
  height : |x| ≤ 1
  middle : |z| < 1
  zero : x = z → J.p = 0
  sign : x ≠ z → 0 < (x-z)*J.p
  slope : x = z → radius x * J.dp < δ

/-- Product length of the logarithmic radius and angular variations. -/
def length (r : ℝ) (v : Space) := √(r^2 + ‖v‖^2)

/-- Logarithmic transverse coordinate and ambient angular variable. -/
abbrev Cylinder := ℝ × Space

/-- Logarithmic time, logarithmic transverse coordinate and ambient angular variable. -/
abbrev Chart := ℝ × Cylinder

/-- Ambient angular projection. -/
def angular (r : Chart) := r.2.2

/-- Tangent angular velocity extended with degree one and remaining velocities with degree zero. -/
structure Extended (X : Chart → Chart) (z : Chart) : Prop where
  unit : ‖angular z‖ = 1
  orthogonal : ∀ᶠ y in 𝓝 z, ⟪angular y,angular (X y)⟫_ℝ = 0
  homogeneous : ∀ᶠ r : ℝ in 𝓝 0,
    X (z + r • (0,0,angular z)) = X z + r • (0,0,angular (X z))

/-- Comparison of the backwards angular drift, full time derivative and tangential derivative with the model. -/
structure Near (X : Chart → Chart) (z : Chart) (J : ℝ → Jet) (η : ℝ) : Prop where
  hom : Extended X z
  velocity : ‖-angular (X z) - (J (height (angular z))).velocity (angular z)‖ ≤ η
  time : ‖(fderiv ℝ X z (1,0)).2‖ ≤ η
  linear : ∀ p : Cylinder, ⟪angular z,p.2⟫_ℝ = 0 →
    ‖-angular (fderiv ℝ X z (0,p)) - (J (height (angular z))).variation (angular z) p.2‖ ≤
      η * length p.1 p.2 ∧ |(fderiv ℝ X z (0,p)).2.1| ≤ η * length p.1 p.2

end Axial

namespace Commutator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Operator norm control of all real derivatives through order n, including the value. -/
def Bounds (n : ℕ) (f : E → F) (x : E) (C : ℝ) :=
  ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C

/-- Classical local regularity and a bound on the full jet at the point. -/
structure JetBound (n : ℕ) (f : E → F) (x : E) (H : ℝ) : Prop where
  regular : ContDiffAt ℝ n f x
  size : Bounds n f x H

end Commutator

namespace Damping

/-- Quantitative divergence and lapse exponent expansions relative to the squared twist. -/
structure Boundary (ε A q D κ : ℝ) : Prop where
  positive : 0 < ε
  size : ε^2 ≤ 1/4
  large : 19/10 ≤ A
  small : A ≤ 2
  height : q ∈ Icc (0:ℝ) 1
  divergence : |D - ε^2 * (q^2 - A/2) / 2| ≤ ε^2/100
  exponent : |κ - ε^2 * A/16| ≤ ε^2/100

end Damping

namespace Extreme

open Axial Commutator Geometry Geometry.Spin Damping

/-- Connection and non-extreme curvature components used by the first Bianchi row. -/
structure Fields where
  AL : ℂ
  BL : ℂ
  Am : ℂ
  Bm : ℂ
  Cm : ℂ
  W₁ : ℂ
  W₂ : ℂ
  mW₁ : ℂ

/-- Accuracy of the radial speed, nonaffinity and screen expansion relative to the boundary data. -/
def Transfer (ε r v : ℝ) (f : Fields) :=
  ∃ A q D κ, Boundary ε A q D κ ∧
    |r - 2*κ| ≤ ε^2 / 120 ∧
    |2*v*f.AL.re + 2*κ| ≤ ε^2 / 120 ∧
    |2*v*f.Cm.re - (2 - D)| ≤ ε^2 / 120

/-- The eight fields read from the Levi-Civita connection and Riemann tensor. -/
def measured (M : Lorentz) (E : Tetrad) (p : Vec) : Fields :=
  let L := coeff M E p (E 1 p)
  ⟨L.A,L.B,onM M E p Coefficients.A,onM M E p Coefficients.B,
    onM M E p Coefficients.C,W M E p 1,W M E p 2,mW M E p 1⟩

/-- Positive optical coordinate v. -/
def vScale (z : Chart) := exp z.1

/-- The power wᵖ where w is the exponential of the second coordinate. -/
def power (p : ℝ) (x : Chart) := exp (x.2.1 * p)

/-- Scale-invariant curvature v²W. -/
def scaled (W₀ : Chart → ℂ) (y : Chart) := vScale y ^ 2 • W₀ y

/-- Connection combination v(4A_L − C_m). -/
def regularSpin (f : Chart → Fields) (y : Chart) :=
  vScale y • (4*(f y).AL - (f y).Cm)

/-- A lifted scaled screen direction at constant v. -/
def ScreenDir (p : Chart → Vec) (E : Tetrad) (z u : Chart) (i : Fin 4) :=
  u.1 = 0 ∧ fderiv ℝ p z u = vScale z • E i (p z)

/-- Chart map and frame realizing the fields on a germ, and the scaled null and screen directions at the point. -/
def Realization (W₀ : Chart → ℂ) (f : Chart → Fields) (X A B : Chart → Chart) (z : Chart) :=
  ∃ (M : Lorentz) (E : Tetrad) (p : Chart → Vec),
    M.IsVacuum ∧ ContDiffAt ℝ 3 M.g (p z) ∧ FrameAt M E (p z) ∧
    DifferentiableAt ℝ p z ∧ fderiv ℝ p z (X z) = vScale z • E 1 (p z) ∧
    ScreenDir p E z (A z) 2 ∧ ScreenDir p E z (B z) 3 ∧
    W₀ =ᶠ[𝓝 z] (fun y => W M E (p y) 0) ∧ f =ᶠ[𝓝 z] (fun y => measured M E (p y))

/-- Scale-invariant first non-extreme component. -/
def firstField (f : Chart → Fields) := scaled (fun y => (f y).W₁)

/-- Mixed shell bounds for both screen vectors, the lower spin terms and curvatures, with one extra derivative of W₁. -/
structure ScreenBounds (n : ℕ) (f : Chart → Fields) (A B : Chart → Chart)
    (z : Chart) (H : ℝ) : Prop where
  left : JetBound n A z H
  right : JetBound n B z H
  spin : JetBound n (fun y => vScale y • (4*(f y).BL - 2*(f y).Am)) z (H * power (-(1/6)) z)
  first : JetBound (n+1) (firstField f) z (H * power (-(1/6)) z)
  second : JetBound n (fun y => vScale y ^ 2 • (f y).W₂) z (H * power (-(1/6)) z)
  shear : JetBound n (fun y => vScale y • (f y).Bm) z (H * power (-(1/6)) z)

/-- Regular trajectory with a geometric realization near each point. Only the starting jet of the extreme curvature is bounded. -/
structure Shell (n : ℕ) (Z : ℝ → Chart) (X A B : Chart → Chart) (R : Chart → ℝ)
    (W₀ : Chart → ℂ) (f : Chart → Fields) (a b H : ℝ) : Prop where
  positive : 0 ≤ H
  duration : a ≤ b
  narrow : ∀ s ∈ Icc a b, (Z s).2.1 ≤ 0
  path : ∀ s ∈ Icc a b, HasDerivAt Z (X (Z s)) s
  geometry : ∀ s ∈ Icc a b, ∀ᶠ y in 𝓝 (Z s),
    Realization W₀ f X A B y ∧ (X y).1 = 1 ∧ (X y).2.1 = R y - 1
  regular : ∀ s ∈ Icc a b, ContDiffAt ℝ (n+1 : ℕ) (scaled W₀) (Z s)
  drift : ∀ s ∈ Icc a b, JetBound n X (Z s) H
  spin : ∀ s ∈ Icc a b, JetBound n (regularSpin f) (Z s) H
  screen : ∀ s ∈ Icc a b, ScreenBounds n f A B (Z s) H
  start : JetBound n (scaled W₀) (Z a) H

end Extreme

/-- Eventual integrability, integrable limit and vanishing integral of the absolute difference. -/
structure StrongL1 {ι X : Type*} [MeasurableSpace X] (l : Filter ι) (μ : Measure X)
    (F : ι → X → ℝ) (f : X → ℝ) : Prop where
  approx : ∀ᶠ i in l, Integrable (F i) μ
  limit : Integrable f μ
  diff : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0)

namespace MovingCut

variable {E : Type*} [NormedAddCommGroup E]

/-- Power majorant in a punctured neighborhood of the crossing on one line. -/
def Envelope (s : Set ℝ) (R C σ c : ℝ) (f : ℝ → E) : Prop :=
  ∀ x ∈ s, x ≠ c → |x - c| < R → ‖f x‖ ≤ C * |x - c| ^ (σ - 1)

end MovingCut

namespace Geometry.Lorentz

variable {ι : Type*}

local instance : NormedAddCommGroup Tri :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Vec) (F := Bilinear)
local instance : NormedSpace ℝ Tri :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := Vec) (F := Bilinear)

/-- Metric and its first Fréchet derivative. -/
def jet (g : Vec → Bilinear) (x : Vec) : Bilinear × Tri := (g x, fderiv ℝ g x)

/-- Levi-Civita symbols evaluated on a first jet. -/
def christoffel (p : Bilinear × Tri) : Coeff :=
  let low := (1/2 : ℝ) • (p.2 + swapFirst p.2 - swapLast.comp (swapFirst p.2))
  (ContinuousLinearMap.compL ℝ Vec Covec Vec p.1.inverse).comp low

/-- Uniform convergence of metric and first derivative to a C¹ Lorentz metric on a compact set. -/
structure MetricLimit (M : ι → Lorentz) (g : Vec → Bilinear)
    (l : Filter ι) (K : Set Vec) : Prop where
  compact : IsCompact K
  inside : ∀ᶠ i in l, K ⊆ (M i).domain
  regular : ∀ x ∈ K, ContDiffAt ℝ 1 g x
  signature : ∀ x ∈ K, ∃ E : Vec ≃L[ℝ] Vec, ∀ a b, g x (E a) (E b) = minkowski a b
  values : TendstoUniformlyOn (fun i => (M i).g) g l K
  first : TendstoUniformlyOn (fun i => fderiv ℝ (M i).g) (fderiv ℝ g) l K

/-- The three non-transverse coordinates. -/
abbrev Base := Fin 3 → ℝ

/-- Insert the transverse coordinate in slot n. -/
def insert (n : Fin 4) : ℝ × Base ≃ᵐ Vec :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) n).symm

/-- Product of a transverse set and a base. -/
def box (n : Fin 4) (J : Set ℝ) (S : Set Base) : Set Vec := insert n '' (J ×ˢ S)

/-- Restriction of a component to the transverse line over y. -/
def onLine (n : Fin 4) (F : Vec → ℝ) (y : Base) (t : ℝ) : ℝ := F (insert n (t, y))

/-- Finite transverse measure, compact base and cuts converging uniformly over the base. -/
structure Crossing (n : Fin 4) (J : Set ℝ) (S : Set Base)
    (l : Filter ι) (z : ι → Base → ℝ) (d : Base → ℝ) (σ : ℝ) : Prop where
  interval : MeasurableSet J
  length : volume J ≠ ⊤
  base : IsCompact S
  positive : 0 < σ
  moves : ∀ h > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ S, |z i y - d y| < h

/-- Measurability of the limit on the box, power bounds at the respective cuts and uniform convergence away from the limiting cut. -/
def Controlled (n : Fin 4) (J : Set ℝ) (S : Set Base)
    (l : Filter ι) (z : ι → Base → ℝ) (d : Base → ℝ) (σ : ℝ)
    (F : ι → Vec → ℝ) (f : Vec → ℝ) : Prop :=
  Measurable ((box n J S).indicator f) ∧
  (∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
    (∀ᶠ i in l, ∀ y ∈ S, MovingCut.Envelope J R C σ (z i y) (onLine n (F i) y)) ∧
    (∀ y ∈ S, MovingCut.Envelope J R C σ (d y) (onLine n f y))) ∧
  (∀ h > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ y ∈ S, ∀ t ∈ J, h ≤ |t - d y| →
    ‖onLine n (F i) y t - onLine n f y t‖ ≤ ε)

/-- Candidate components of the Riemann operator in the chart. -/
abbrev Components := Vec → Vec → Vec → Vec → Vec

/-- Commutator of the two connection matrices applied to c. -/
def quadraticTerm (G : Vec → Coeff) (a b c : Vec) (j : Fin 4) (x : Vec) : ℝ :=
  G x a (G x b c) j - G x b (G x a c) j

/-- The weak curvature identity for all C¹ tests supported in the box, including tests meeting the cut. -/
def IsCurvatureComponent (K : Set Vec) (G : Vec → Coeff)
    (a b c : Vec) (j : Fin 4) (r : Vec → ℝ) : Prop :=
  IntegrableOn r K ∧ ∀ ψ : Vec → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ K →
    (∫ x in K, r x * ψ x) =
      -(∫ x in K, G x b c j * D a ψ x) +
       (∫ x in K, G x a c j * D b ψ x) +
       (∫ x in K, quadraticTerm G a b c j x * ψ x)

end Geometry.Lorentz

end Marked

/-!
## Conversion to the mathematical library

The registry signatures above are self-contained. This section gives
the data translations. In particular the connection, Riemann tensor,
operators, norms, Bianchi components and power weights reduce to the
same formulas by definitional equality.
-/

namespace Marked

def Geometry.Lorentz.metric (M : Geometry.Lorentz) : Vacuum.Geometry.Lorentz :=
  ⟨M.domain,M.isOpen,M.g,M.regular,M.tetrad⟩

theorem Geometry.Spin.FrameAt.metric {M : Geometry.Lorentz} {E : Geometry.Spin.Tetrad}
    {x : Geometry.Vec} (h : Geometry.Spin.FrameAt M E x) :
    Vacuum.Geometry.Spin.FrameAt M.metric E x := by
  refine ⟨?_,h.diff⟩
  filter_upwards [h.near] with y a
  exact ⟨⟨a.screen.at_point,a.screen.nz,a.screen.null,a.screen.orth,a.screen.regular⟩,
    ⟨a.partner.paired,a.partner.null,a.partner.orth⟩,a.unit⟩

def Axial.Jet.data (j : Axial.Jet) : Vacuum.Axial.Jet := ⟨j.p,j.h,j.dp,j.dh⟩

def Extreme.Fields.data (f : Extreme.Fields) : Vacuum.Extreme.Fields :=
  ⟨f.AL,f.BL,f.Am,f.Bm,f.Cm,f.W₁,f.W₂,f.mW₁⟩

namespace Commutator
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem toLibrary {n : ℕ} {f : E → F} {x : E} {H : ℝ} :
    JetBound n f x H ↔ Vacuum.Commutator.JetBound n f x H :=
  ⟨fun h => ⟨h.regular,h.size⟩,fun h => ⟨h.regular,h.size⟩⟩
end Commutator


namespace Extreme
open Axial Commutator

theorem toShell {n : ℕ} {Z : ℝ → Chart} {X A B : Chart → Chart} {R : Chart → ℝ}
    {W : Chart → ℂ} {f : Chart → Fields} {a b H : ℝ}
    (h : Shell n Z X A B R W f a b H) :
    Vacuum.Extreme.Shell n Z X A B R W (Fields.data ∘ f) a b H := by
  refine ⟨h.positive,h.duration,h.narrow,h.path,?_,h.regular,
    fun s hs => toLibrary.mp (h.drift s hs),
    fun s hs => toLibrary.mp (h.spin s hs),?_,toLibrary.mp h.start⟩
  · intro s hs
    filter_upwards [h.geometry s hs] with y hy
    obtain ⟨⟨M,E,p,hv,hg,hE,hp,hX,hA,hB,hw,hf⟩,h₁,h₂⟩ := hy
    refine ⟨⟨M.metric,E,p,hv,hg,hE.metric,hp,hX,hA,hB,hw,?_⟩,h₁,h₂⟩
    filter_upwards [hf] with z hz
    exact congrArg Fields.data hz
  · intro s hs
    have q := h.screen s hs
    exact ⟨toLibrary.mp q.left,toLibrary.mp q.right,toLibrary.mp q.spin,
      toLibrary.mp q.first,toLibrary.mp q.second,toLibrary.mp q.shear⟩

end Extreme
end Marked

namespace Marked.Extreme
open Axial Commutator
variable {n : ℕ} {V ε d mid : ℝ} {J : ℝ → Jet}

/-- Uniform mixed curvature estimate, in logarithmic coordinates.
Fix the drift bound V, the positive twist and the axial expansion gap.
One first-jet accuracy works for every launch ratio K/L. After that
ratio and the other shell bounds are chosen, one constant controls
the complete n-jet on every allowed trajectory, for every repair radius.
The statement does not produce these trajectories or their initial data. -/
theorem uniform_extreme_estimate (hn : 1 ≤ n) (hV : 0 < V) (he : 0 < ε) (hε : ε^2 ≤ 1/4)
    (hd : 0 < d) (hgap : (n:ℝ)*(4*d) < ε^2/8) (hm : |mid| < 1)
    (hp : ContinuousOn (fun x => (J x).p) (Icc (-1) 1))
    (hp' : ContinuousOn (fun x => (J x).dp) (Icc (-1) 1))
    (hh' : ContinuousOn (fun x => (J x).dh) (Icc (-1) 1))
    (hs : ∀ x ∈ Icc (-1:ℝ) 1, Shape (J x) d mid x) :
    ∃ η : ℝ, 0 < η ∧ ∀ L K H : ℝ, 0 < L → L ≤ K → 0 ≤ H →
      ∃ M : ℝ, 0 < M ∧ ∀ (r a b : ℝ) (Z : ℝ → Chart) (X A B : Chart → Chart)
        (R : Chart → ℝ) (W₀ : Chart → ℂ) (f : Chart → Fields),
        0 < r → (Z a).1 = a → L*r ≤ vScale (Z a) →
        Shell n Z X A B R W₀ f a b H → (∀ s ∈ Icc a b, JetBound 1 X (Z s) V) →
        (∀ s ∈ Icc a b, K*r ≤ vScale (Z s) →
          Transfer ε (R (Z s)) (vScale (Z s)) (f (Z s)) ∧ Near X (Z s) J η) →
        ∀ s ∈ Icc a b, JetBound n (scaled W₀) (Z s)
          (M * exp (Z s).2.1 ^ (-1+ε^2/64)) := by
  have sh (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      Vacuum.Axial.Shape ((J x).data) d mid x :=
    let h := hs x hx
    ⟨h.height,h.middle,h.zero,h.sign,h.slope⟩
  obtain ⟨η,pos,q⟩ := Vacuum.Extreme.signed_strip (J := Jet.data ∘ J)
    hn hV he hε hd hgap hm hp hp' hh' sh
  refine ⟨η,pos,?_⟩
  intro L K H hL hK hH
  obtain ⟨M,hM,est⟩ := q L K H hL hK hH
  refine ⟨M,hM,?_⟩
  intro r a b Z X A B R W f hr hZ hv shell v late s h
  refine toLibrary.mpr (est r a b Z X A B R W (Fields.data ∘ f) hr hZ hv
    (toShell shell) (fun t ht => toLibrary.mp (v t ht)) ?_ s h)
  intro t ht hk
  obtain ⟨⟨U,e,D,k,c,Δ⟩,near⟩ := late t ht hk
  exact ⟨⟨U,e,D,k,⟨c.positive,c.size,c.large,c.small,c.height,c.divergence,c.exponent⟩,Δ⟩,
    ⟨⟨near.hom.unit,near.hom.orthogonal,near.hom.homogeneous⟩,near.velocity,near.time,
      near.linear⟩⟩

end Marked.Extreme

namespace Marked.Geometry.Lorentz
variable {ι : Type*} {l : Filter ι} {M : ι → Lorentz} {g : Vec → Bilinear}
    {n : Fin 4} {J : Set ℝ} {S : Set Base} {z : ι → Base → ℝ}
    {d : Base → ℝ} {σ : ℝ}

/-- With uniform first-jet convergence and subcritical pointwise
power bounds on curvature near moving cuts, the componentwise limit
is the entire distributional Riemann tensor in the open box, with no
additional measure on the cut. The Ricci contraction vanishes a.e.
The theorem assumes the geometric estimates separately from transport. -/
theorem vacuum_junction [NeBot l] (h : Crossing n J S l z d σ)
    (H : MetricLimit M g l (box n J S)) (vac : ∀ᶠ i in l, (M i).IsVacuum)
    (r : Components)
    (bound : ∀ a b c j, Controlled n J S l z d σ
      (fun i x => (M i).R x a b c j) (fun x => r x a b c j)) :
    (∀ a b c j, StrongL1 l (volume.restrict (box n J S))
      (fun i x => (M i).R x a b c j) (fun x => r x a b c j)) ∧
    (∀ a b c j, IsCurvatureComponent (box n J S) (christoffel ∘ jet g)
      a b c j (fun x => r x a b c j)) ∧
    (∀ b c, ∀ᵐ x ∂volume.restrict (box n J S), (∑ j, r x (axis j) b c j) = 0) := by
  have hc : Vacuum.Geometry.Lorentz.Crossing n J S l z d σ :=
    ⟨h.interval,h.length,h.base,h.positive,h.moves⟩
  have hm : Vacuum.Geometry.Lorentz.MetricLimit (metric ∘ M) g l (box n J S) :=
    ⟨H.compact,H.inside,H.regular,H.signature,H.values,H.first⟩
  obtain ⟨hl,hw,hr⟩ := Vacuum.Geometry.Lorentz.crossing_vacuum hc hm vac r bound
  refine ⟨?_,hw,hr⟩
  intro a b c j
  have u := hl a b c j
  exact ⟨u.approx,u.limit,u.diff⟩

end Marked.Geometry.Lorentz
