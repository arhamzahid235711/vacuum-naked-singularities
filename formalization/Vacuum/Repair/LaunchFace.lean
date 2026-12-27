module

public import Vacuum.Repair.LaunchAlgebra

/-!
# Matching compact initial samples to the uncut spacelike data on a ball
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

def sample (A : Data) : Samples :=
  fun k => if k.1 then A.curv k.2.1 k.2.2 else (A-Data.flat).met k.2.1 k.2.2

def row (W : Samples) (y : Space) := atPoint (spatialLayer W) y

def Rates (U : Column Entry) (y : Space) : Quads := fun i => td (U i) (0,y)

structure Initialized (p : Space) (R : ℝ) (A : Data) (U : Column Entry) : Prop where
  values : ∀ y ∈ ball p R, current U (face y) = spatialBlock (row (sample A) y)
  rates : ∀ y ∈ ball p R, Rates U y = rateBlock (row (sample A) y)

variable {U : Column Entry} {A : Data} {W : Samples} {T R r : ℝ} {p y : Space}
    {B : Band harmonic r}

lemma row_agree (he : ∀ x ∈ ball p R, ∀ i, W i x = sample A i x) (hy : y ∈ ball p R) :
    row W y = row (sample A) y := by
  ext i
  rcases i with ⟨_|k,i⟩
  · exact he y hy i
  have h : W i =ᶠ[𝓝 y] sample A i :=
    (isOpen_ball.eventually_mem hy).mono fun _ hz => he _ hz i
  exact D_congr h _

theorem initialized (h : Evolved B T R (start W) U)
    (he : ∀ y ∈ ball 0 R, ∀ i, W i y = sample A i y) :
    Initialized 0 R A U := by
  constructor
  · intro y hy
    rw [← row_agree he hy,face,current_pack]
    exact funext fun i => congrFun (h.initial i) y
  intro y hy
  rw [← row_agree he hy]
  exact funext fun i => h.derivative y (by simpa using hy) i

lemma sample_christ (A : Data) (y : Space) (l i j : Index) :
    christ3 l i j (row (sample A) y) = A.first l i j y := by
  have he (a b c : Index) : row (sample A) y (some a,false,b,c) = A.dg a b c y := by
    change diff a (A.met b c - fun _ => eucl b c) y = diff a (A.met b c) y
    simp [diff,Pi.sub_def,fderiv_sub_const]
  rw [christ3,he,he,he,Data.first]
  ring

lemma block_metric (ha : A.SymmAt y) (i j : Index) :
    metric (spatialBlock (row (sample A) y)) (unit4 i.succ) (unit4 j.succ) = A.g y i j := by
  rw [metric_entry,minkowski_axis]
  change sign j.succ * unit4 i.succ j.succ +
    ((A.g y i j - eucl i j)+(A.g y j i - eucl j i))/2 = _
  simp [unit4,sign,eucl,eq_comm,ha.1 i j]

lemma block_lapse (q : Layer3) : metric (spatialBlock q) (unit4 0) (unit4 0) = -1 := by
  simp [metric_entry,minkowski_axis,unit4,sign,mean,spatialBlock]

lemma block_shift (q : Layer3) (i : Index) :
    metric (spatialBlock q) (unit4 0) (unit4 i.succ) = 0 := by
  simp [metric_entry,minkowski_axis,unit4,sign,mean,spatialBlock]

lemma block_normal (ha : A.SymmAt y) (i j : Index) :
    mean (rateBlock (row (sample A) y)) i.succ j.succ = -2 * A.K y i j := by
  change (-2 * A.K y i j + -2 * A.K y j i)/2 = _
  rw [ha.2]
  ring

end Einstein
end Vacuum.Repair
