module

public import Vacuum.Repair.Data

/-!
# The Hamiltonian and momentum constraints

Indices i,j are the Ricci slots, and k,l are the contracted curvature
and output slots. First-kind Christoffel symbols carry their lowered
output first. The momentum uses the difference of covariant derivatives
of K, with the common connection term cancelled.

We solve the equivalent system obtained by multiplying the scalar row
by det(g)^3 and the vector row by det(g)^2. This leaves polynomial
operations only and preserves the flat linearization.
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair.Data

variable (D : Data)

def first (l i j : Index) : Scalar := fun x =>
  (2:ℝ)⁻¹ * (D.dg i l j x + D.dg j l i x - D.dg l i j x)

def dFirst (p l i j : Index) : Scalar := fun x =>
  (2:ℝ)⁻¹ * (D.ddg p i l j x + D.ddg p j l i x - D.ddg p l i j x)

def principalR (i j k l : Index) : Scalar :=
  D.dFirst k l i j - D.dFirst j l i k

def lowerR (i j k l a b : Index) : Scalar :=
  D.first a j l * D.first b i k - D.first a k l * D.first b i j

def fundamentalK (i j k l : Index) : Scalar :=
  D.curv i j * D.curv k l - D.curv i l * D.curv j k

def principalK (i j k : Index) : Scalar :=
  D.dk j k i - D.dk i j k

def lowerK (i j k a b : Index) : Scalar :=
  D.first b i k * D.curv j a - D.first b j k * D.curv a i

def blockedR (i j k l : Index) : Scalar := fun x =>
  D.principalR i j k l x + ∑ a, ∑ b, D.inv a b x * D.lowerR i j k l a b x

def blockedK (i j k : Index) : Scalar := fun x =>
  D.principalK i j k x + ∑ a, ∑ b, D.inv a b x * D.lowerK i j k a b x

def hamiltonian : Scalar := fun x =>
  ∑ i, ∑ j, ∑ k, ∑ l, D.inv i j x * D.inv k l x *
    (D.blockedR i j k l x + D.fundamentalK i j k l x)

def momentum (i : Index) : Scalar := fun x =>
  ∑ j, ∑ k, D.inv j k x * D.blockedK i j k x

def phi : Potential := fun x => (D.hamiltonian x, fun i => D.momentum i x)

structure VacuumAt (x : Space) : Prop where
  symmetric : D.SymmAt x
  metric : D.positive x
  nonsingular : D.det x ≠ 0
  constraints : D.phi x = 0

def linearH : Scalar := fun x => ∑ i, ∑ k, D.principalR i i k k x

def linearM (i : Index) : Scalar := fun x => ∑ j, D.principalK i j j x

def linear : Potential := fun x => (D.linearH x, fun i => D.linearM i x)

def remH (i j k l : Index) : Scalar := fun x =>
  (D.adj i j x * D.adj k l x * D.det x - eucl i j * eucl k l) * D.principalR i j k l x +
  D.adj i j x * D.adj k l x *
    (D.det x * D.fundamentalK i j k l x +
      ∑ a, ∑ b, D.adj a b x * D.lowerR i j k l a b x)

def remM (i j k : Index) : Scalar := fun x =>
  (D.adj j k x * D.det x - eucl j k) * D.principalK i j k x +
    D.adj j k x * ∑ a, ∑ b, D.adj a b x * D.lowerK i j k a b x

def nonlinear : Potential := fun x =>
  (∑ i, ∑ j, ∑ k, ∑ l, D.remH i j k l x, fun i => ∑ j, ∑ k, D.remM i j k x)

def cleared : Potential := D.linear + D.nonlinear

lemma diagH (x : Space) :
    D.linearH x = ∑ i, ∑ j, ∑ k, ∑ l, eucl i j * eucl k l * D.principalR i j k l x := by
  simp [linearH, eucl]

lemma diagM (x : Space) (i : Index) :
    D.linearM i x = ∑ j, ∑ k, eucl j k * D.principalK i j k x := by
  simp [linearM, eucl]

lemma clear_H_row {x : Space} (hd : D.det x ≠ 0) (i j k l : Index) :
    eucl i j * eucl k l * D.principalR i j k l x + D.remH i j k l x =
      D.det x ^ 3 * (D.inv i j x * D.inv k l x *
        (D.blockedR i j k l x + D.fundamentalK i j k l x)) := by
  simp only [remH, blockedR, inv, mul_assoc (D.det x)⁻¹, ← Finset.mul_sum]
  field_simp
  ring

lemma clear_M_row {x : Space} (hd : D.det x ≠ 0) (i j k : Index) :
    eucl j k * D.principalK i j k x + D.remM i j k x =
      D.det x ^ 2 * (D.inv j k x * D.blockedK i j k x) := by
  simp only [remM, blockedK, inv, mul_assoc (D.det x)⁻¹, ← Finset.mul_sum]
  field_simp
  ring

theorem clear_H {x : Space} (hd : D.det x ≠ 0) :
    (D.cleared x).1 = D.det x ^ 3 * D.hamiltonian x := by
  change D.linearH x + (∑ i, ∑ j, ∑ k, ∑ l, D.remH i j k l x) = _
  rw [diagH]
  simp only [← Finset.sum_add_distrib, clear_H_row D hd, hamiltonian, Finset.mul_sum]

theorem clear_M {x : Space} (hd : D.det x ≠ 0) (i : Index) :
    (D.cleared x).2 i = D.det x ^ 2 * D.momentum i x := by
  change D.linearM i x + (∑ j, ∑ k, D.remM i j k x) = _
  rw [diagM]
  simp only [← Finset.sum_add_distrib, clear_M_row D hd, momentum, Finset.mul_sum]

theorem clear_iff {x : Space} (hd : D.det x ≠ 0) :
    D.cleared x = 0 ↔ D.phi x = 0 := by
  rw [Prod.ext_iff, Prod.ext_iff, funext_iff, funext_iff]
  simp only [clear_H D hd, clear_M D hd, phi, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  simp [hd]

end Vacuum.Repair.Data
