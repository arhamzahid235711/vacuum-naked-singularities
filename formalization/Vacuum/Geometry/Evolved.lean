module

public import Vacuum.Geometry.SignedFrame
public import Vacuum.Geometry.LaunchTrace
import Mathlib.Tactic.Linarith

/-! Normalizing the actual two angular presentations of an evolved
chain. The only additional numerical bootstrap here is the compensated
angular expansion on the front. Clock, trace and launch estimates are
outputs of the signed inequalities. -/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Spin.Spherical.Launch

open Calc Filter Set Round MeasureTheory Shell

structure Along (n N : ℕ) (c B : ℝ) (H J : ℕ → Side) : Prop where
  sphere : ∀ i ≤ N, IncomingAtlas (ratios (-c) (1/5)) n (H i).M (J i).M
    (H i).E (J i).E (H i).f (J i).f
  front : ∀ i < N, ∀ z, ScaleMatch 2 (H (i+1)).M (H i).M (H (i+1)).E (H i).E
    (Front.dilate 2) (place 0 1 z)
  gradient : ∀ i ≤ N, Front.amount n (Front.gradient (H i).M (H i).E) ≤ B^2

structure Evolved (n N : ℕ) (c B η : ℝ) (H J : ℕ → Side) : Prop
    extends GeometricChain n N c B η H J where
  first : Along n N c B H J
  second_side : Along n N c B J H

namespace Evolved

variable {n N : ℕ} {c B η A D : ℝ} {C : Cutoff} {H J : ℕ → Side}
  (g : Evolved n N c B η H J)

theorem reverse (g : Evolved n N c B η H J) : Evolved n N c B η J H :=
  ⟨g.toGeometricChain.reverse,g.second_side,g.first⟩

def Full (n N : ℕ) (c η B : ℝ) (H J : ℕ → Side) (D : ℝ) :=
  ∀ i ≤ N, sheetCost (H i) (J i) n (-c) (1/5) η B ≤ D

theorem Full.swap (h : Full n N c η B H J D) : Full n N c η B J H D := by
  intro i hi
  simpa only [sheetCost,annularEnergy,add_comm ((H i).mass n (-c) (1/5))] using h i hi

include g

theorem base_cost (hd : Full n N c η B H J D) : η^2 + B^4 ≤ D := by
  apply le_trans _ (hd 0 (Nat.zero_le _))
  unfold sheetCost
  rw [add_assoc]
  exact le_add_of_nonneg_left ((g.step 0 (Nat.zero_le _)).volume_pos le_rfl)

theorem atlas (i : ℕ) (hi : i ≤ N) (v : ℝ) (hv : v ∈ doubled) :
    Atlas (H i).M (J i).M (H i).E (J i).E n 0 v := by
  have hm : ((0:ℝ),v) ∈ ratios (-c) (1/5) :=
    ⟨hv,by simpa only [zero_div] using (g.step i hi).band.zero⟩
  exact (g.first.sphere i hi).atlas _ hm

def Satisfied (n N : ℕ) (c A : ℝ) (H : ℕ → Side) :=
  ∀ i ≤ N,
    Attains (RatioBand.strip (-c) (1/5)) (sumSq n (Front.lapse (H i).M (H i).E)) A ∧
    Front.amount n (fun x => W (H i).M (H i).E x 3) ≤ A ∧
    Front.amount n (fun x => W (H i).M (H i).E x 4) ≤ A

def build (g : Evolved n N c B η H J) (h : Satisfied n N c A H) (i : ℕ) :
    Front.Piece n :=
  let j := min i N
  let hj := min_le_right i N
  let s := g.step j hj
  let m := s.left.moving
  ⟨(H j).M,(H j).E,-c,1/5,B,B,A,s.pos,s.band,
    ⟨m.toRayBudget,m.front,fun v hv => (g.atlas _ hj v hv).regular₁⟩,
    m.outgoing,g.first.gradient j hj,(h j hj).1,(h j hj).2.1,(h j hj).2.2⟩

theorem aligned (h : Satisfied n N c A H) (j : Satisfied n N c A J) (i : ℕ) :
    Front.Aligned (g.build h i) (g.reverse.build j i) :=
  ⟨rfl,rfl,rfl,g.atlas _ (min_le_right i N),g.reverse.atlas _ (min_le_right i N)⟩

theorem linked (h : Satisfied n N c A H) {i : ℕ} (hi : i < N) :
    Front.Linked (g.build h i) (g.build h (i+1)) := by
  change ∀ z, ScaleMatch 2 (H (min (i+1) N)).M (H (min i N)).M (H (min (i+1) N)).E
    (H (min i N)).E (Front.dilate 2) (place 0 1 z)
  rw [min_eq_left hi,min_eq_left hi.le]
  exact g.first.front _ hi

theorem primed (h : Satisfied n N c A H) :
    First n (g.build h 0).M (g.build h 0).E (H 0).f (H 0).z c η := by
  change First n (H (min 0 N)).M (H (min 0 N)).E _ _ _ _
  rw [min_eq_left (Nat.zero_le _)]
  exact g.core

theorem field (h : Satisfied n N c A H) (t : Front.Channel) {i : ℕ} (hi : i ≤ N) :
    t.field (g.build h i) = FrontData.component t (H i).M (H i).E := by
  cases t <;> simp only [Front.Channel.field,build,FrontData.component,min_eq_left hi]

end Evolved

end Vacuum.Geometry.Spin.Spherical.Launch
