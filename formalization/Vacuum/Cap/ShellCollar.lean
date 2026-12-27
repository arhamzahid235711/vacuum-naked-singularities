module

public import Vacuum.Cap.DyadicPatches
public import Vacuum.Cap.PositiveCover

/-!
# Open collars from three consecutive dyadic shells

At v=1 and v=2 the same argument as on the interior is available
after joining the ordinary estimates on the two adjacent pieces.
No additional uniform estimate over an enlarged scale interval is
assumed.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Spin Shell Spherical Round Calc Front Set Filter Topology

def reach (c a b : ℝ) := dilate c ⁻¹' band a b

def wide (a b : ℝ) := reach 2 a b ∪ band a b ∪ reach (1/2) a b

def regularBand (a b : ℝ) := interior (wide a b) ∩ {x : Vec | x 0 ≠ 0}

variable {M N L R : ℕ → Lorentz} {E F A B : ℕ → Tetrad}
    {a b d c : ℝ} {n k : ℕ} {K U V : Set Vec} {x : Vec}

theorem band_closed (a b : ℝ) : IsClosed (band a b) := by
  have he : band a b = {x : Vec | x 1 ∈ Icc (1:ℝ) 2} ∩
      {x | a * x 1 ≤ x 0} ∩ {x | x 0 ≤ b * x 1} := by
    ext y
    constructor
    · rintro ⟨hv,hw⟩
      have hp := zero_lt_one.trans_le hv.1
      exact ⟨⟨hv,(le_div_iff₀ hp).mp hw.1⟩,(div_le_iff₀ hp).mp hw.2⟩
    rintro ⟨⟨hv,h₁⟩,h₂⟩
    have hp := zero_lt_one.trans_le hv.1
    exact ⟨hv,(le_div_iff₀ hp).mpr h₁,(div_le_iff₀ hp).mpr h₂⟩
  rw [he]
  exact ((isClosed_Icc.preimage (continuous_apply 1)).inter
    (isClosed_le (continuous_const.mul (continuous_apply 1)) (continuous_apply 0))).inter
      (isClosed_le (continuous_apply 0) (continuous_const.mul (continuous_apply 1)))

theorem reach_closed (c a b : ℝ) : IsClosed (reach c a b) :=
  (band_closed a b).preimage (dilate c).continuous

theorem reaches (hc : c ≠ 0) (ht : c*x 1 ∈ Icc 1 2) (hs : x 0/x 1 ∈ Icc a b) :
    x ∈ reach c a b := by
  refine ⟨ht,?_⟩
  rwa [Units.normal₀,Units.normal₁,mul_div_mul_left _ _ hc]

theorem covers (ht : x 1 ∈ Icc (1/2:ℝ) 4) (hs : x 0/x 1 ∈ Icc a b) :
    x ∈ wide a b := by
  rcases le_total (x 1) 1 with hu|hu
  · exact .inl (.inl (reaches (by norm_num) ⟨by linarith [ht.1],by linarith⟩ hs))
  rcases le_total (x 1) 2 with hv|hv
  · exact .inl (.inr ⟨⟨hu,hv⟩,hs⟩)
  exact .inr (reaches (by norm_num) ⟨by linarith,by linarith [ht.2]⟩ hs)

theorem covered (ht : x 1 ∈ Ioo (1/2:ℝ) 4) (hs : x 0/x 1 ∈ Ioo a b) :
    x ∈ interior (wide a b) := by
  have hv := (continuous_apply (A:=fun _ : Slot => ℝ) 1).continuousAt (x := x)
  have hu := (continuous_apply (A:=fun _ : Slot => ℝ) 0).continuousAt (x := x)
  have hr := hu.div hv (show x 1 ≠ 0 by linarith [ht.1])
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv.eventually (isOpen_Ioo.eventually_mem ht),
    hr.eventually (isOpen_Ioo.eventually_mem hs)] with y hy hh
  exact covers (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hh)

theorem through_shell (ha : a ≤ 0) (hb : 1/5 < b) : positiveShell ⊆ regularBand a b := by
  intro y hy
  have hp := zero_lt_one.trans_le hy.1.1
  have hh : y 0/y 1 ≤ 1/5 := (div_le_iff₀ hp).mpr (by linarith [hy.2.2])
  exact ⟨covered ⟨by linarith [hy.1.1],by linarith [hy.1.2]⟩
    ⟨ha.trans_lt (div_pos hy.2.1 hp),hh.trans_lt hb⟩,hy.2.1.ne'⟩

theorem openBand (a b : ℝ) : IsOpen (regularBand a b) :=
  isOpen_interior.inter (isOpen_ne_fun (continuous_apply 0) continuous_const)

end Vacuum.Cap
