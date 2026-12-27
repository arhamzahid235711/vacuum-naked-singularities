module

public import Vacuum.Instability.Directions

/-!
# Operators on the two-dimensional cuts

All components use the angular coordinate basis. We use
R^d_{c a b} v^c = ([∇a,∇b]v)^d. The angular connection, the
deformation and its divergence are computed from the cut metric.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Vacuum.Exterior
open Geometry Global
open scoped Matrix.Norms.Frobenius
attribute [-instance] instTopologicalSpaceMatrix

namespace Angular
abbrev Idx := Fin 2
abbrev Two := Label → Screen
abbrev One := Label → Label
abbrev Scalar := Label → ℝ
abbrev e := FlatCone.basis

def d (i : Idx) (f : Scalar) (x : Label) := D (e i) f x
def dm (A : Two) (i j k : Idx) (x : Label) := d i (fun y => A y j k) x
def dv (b : One) (i j : Idx) (x : Label) := d i (fun y => b y j) x

def Γ (g : Two) (i j k : Idx) (x : Label) :=
  (∑ l, (g x)⁻¹ i l * (dm g j k l x + dm g k j l x - dm g l j k x)) / 2

def R (g : Two) (i j k l : Idx) (x : Label) :=
  d k (Γ g i l j) x - d l (Γ g i k j) x +
  ∑ m, (Γ g i k m x * Γ g m l j x - Γ g i l m x * Γ g m k j x)

def gauss (g : Two) (x : Label) :=
  (∑ j, ∑ l, (g x)⁻¹ j l * ∑ i, R g i j i l x) / 2

def grad (g : Two) (f : Scalar) (x : Label) : Label :=
  fun i => ∑ j, (g x)⁻¹ i j * d j f x

def inner (g : Two) (η ζ : One) (x : Label) :=
  ∑ i, ∑ j, (g x)⁻¹ i j * η x i * ζ x j

def contract (g H L : Two) (x : Label) :=
  ∑ i, ∑ j, ∑ k, ∑ l, (g x)⁻¹ i k * (g x)⁻¹ j l * H x i j * L x k l

def tr (g H : Two) (x : Label) := ∑ i, ∑ j, (g x)⁻¹ i j * H x i j

def divV (g : Two) (b : One) (x : Label) :=
  ∑ i, (dv b i i x + ∑ j, Γ g i i j x * b x j)

def cov (g : Two) (η : One) (x : Label) : Screen :=
  fun i j => dv η i j x - ∑ k, Γ g k i j x * η x k

def covTwo (g H : Two) (i j k : Idx) (x : Label) :=
  dm H i j k x - ∑ l, (Γ g l i j x * H x l k + Γ g l i k x * H x j l)

def divergence (g H : Two) (x : Label) : Label :=
  fun k => ∑ i, ∑ j, (g x)⁻¹ i j * covTwo g H i j k x

def act (b : One) (f : Scalar) (x : Label) := D (b x) f x

def lieOne (b η : One) (x : Label) : Label :=
  fun i => ∑ j, (b x j * dv η j i x + η x j * dv b i j x)

def lie (b : One) (H : Two) (x : Label) : Screen :=
  fun i j => ∑ l, (b x l * dm H l i j x + H x l j * dv b i l x + H x i l * dv b j l x)

def deformation (g : Two) (b : One) (x : Label) :=
  lie b g x - divV g b x • g x

end Angular
end Vacuum.Exterior
