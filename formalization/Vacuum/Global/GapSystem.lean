module

public import Vacuum.Global.GapRates

/-!
# Differential system for the complete error

The Maxwell residuals contain no derivative of an error other than the
displayed principal derivatives. Both residuals and every timelike
transport derivative are bounded by the same total error size.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

def direction (F : Vec → Matrix4) (i : Fin 4) (f : Vec → ℝ) (x : Vec) :=
  D (column F i x) f x

def electric (F : Vec → Matrix4) (q : Field) (j : Fin 3) (x : Vec) :=
  direction F 0 (q 0 j.succ) x -
    ∑ i : Fin 3, direction F i.succ (q i.succ j.succ) x

def magnetic (F : Vec → Matrix4) (q : Field) (i j : Fin 3) (x : Vec) :=
  direction F 0 (q i.succ j.succ) x +
    direction F i.succ (q j.succ 0) x + direction F j.succ (q 0 i.succ) x

def Alternating (q : Field) : Prop := ∀ i j x, q i j x = -q j i x

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

structure Dynamics (U p : Vec) (F : Vec → Matrix4) (a : ι → Vec → ℝ)
    (Q : κ → Field) : Prop where
  reg : ContDiffAt ℝ 1 F p
  areg : ∀ i, ContDiffAt ℝ 1 (a i) p
  qreg : ∀ k i j, ContDiffAt ℝ 1 (Q k i j) p
  alt : ∀ k, Alternating (Q k)
  rate : ∀ i, D U (a i) =O[𝓝 p] size a Q
  div : ∀ k j, electric F (Q k) j =O[𝓝 p] size a Q
  cyc : ∀ k i j, magnetic F (Q k) i j =O[𝓝 p] size a Q

namespace Comparison
variable {C : Comparison} {p : Vec}

def error (C : Comparison) (k : Pairs) (v i j : Fin 4) (x : Vec) :=
  lower C.M C.N C.Φ C.J (C.e i) (C.e j) (C.e k.1) (C.e k.2) x (C.e v x)

def lead (C : Comparison) (k : Pairs) (v i j : Fin 4) (x : Vec) :=
  principal C.M C.N C.Φ C.J x (C.e v x) (C.e i x) (C.e j x) (C.e k.1 x) (C.e k.2 x)

theorem alternating (C : Comparison) (k : Pairs) : Alternating (C.q k) := by
  intro i j x
  unfold q movingGap tensorGap
  rw [C.N.rm_skew,C.M.rm_skew]
  abel

namespace Local
variable (h : C.Local p)
include h

theorem q_reg (k : Pairs) (i j : Fin 4) : ContDiffAt ℝ 1 (C.q k i j) p :=
  (h.here.moving (h.reg i) (h.reg j) (h.reg k.1) (h.reg k.2)).1

theorem q_rate (k : Pairs) (v i j : Fin 4) :
    direction C.F v (C.q k i j) p = C.lead k v i j p + C.error k v i j p :=
  (h.here.moving (h.reg i) (h.reg j) (h.reg k.1) (h.reg k.2)).2 (C.e v p)

theorem errorO (k : Pairs) (v i j : Fin 4) : C.error k v i j =O[𝓝 p] C.R :=
  h.lowerO v i j k.1 k.2

theorem div_lead (hm : C.M.IsVacuum) (hn : C.N.IsVacuum) (k : Pairs) (j : Fin 4) :
    C.lead k 0 0 j p = ∑ i : Fin 3, C.lead k i.succ i.succ j p := by
  have he : ∑ i, sign i * C.lead k i i j p = 0 :=
    h.here.principal_divergence h.frame.self_of_nhds hm hn (C.e j p) (C.e k.1 p) (C.e k.2 p)
  simp [Fin.sum_univ_succ,sign] at he ⊢
  linarith

theorem electricO (hm : C.M.IsVacuum) (hn : C.N.IsVacuum) (k : Pairs) (j : Fin 3) :
    electric C.F (C.q k) j =O[𝓝 p] C.R := by
  apply ((h.errorO k 0 0 j.succ).sub (sumO (fun i : Fin 3 =>
    h.errorO k i.succ i.succ j.succ))).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby] with x hx
  unfold electric
  simp only [hx.q_rate,Finset.sum_add_distrib,hx.div_lead hm hn]
  abel

theorem magneticO (k : Pairs) (i j : Fin 3) :
    magnetic C.F (C.q k) i j =O[𝓝 p] C.R := by
  apply (((h.errorO k 0 i.succ j.succ).add (h.errorO k i.succ j.succ 0)).add
    (h.errorO k j.succ 0 i.succ)).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby] with x hx
  have he : C.lead k 0 i.succ j.succ x + C.lead k i.succ j.succ 0 x +
      C.lead k j.succ 0 i.succ x = 0 :=
    hx.here.principal_cyclic (C.e 0 x) (C.e i.succ x) (C.e j.succ x)
      (C.e k.1 x) (C.e k.2 x)
  unfold magnetic
  simp only [hx.q_rate]
  linear_combination -he

theorem dynamics (hm : C.M.IsVacuum) (hn : C.N.IsVacuum) :
    Dynamics C.U p C.F C.a C.q :=
  ⟨h.regular,h.a_reg,h.q_reg,C.alternating,h.a_rate,h.electricO hm hn,h.magneticO⟩

end Local
end Comparison
end Vacuum.Global.Restart
