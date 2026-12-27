module

public import Vacuum.Global.FieldCurrent

/-!
# Error energy controls the current and its divergence

No derivatives of the gap coefficients, nor derivatives of the
vacuum curvature beyond first order, occur in these estimates.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
namespace Vacuum.Global.Restart
open Geometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p U : Vec} {F : Vec → Matrix4} {a : ι → Vec → ℝ} {Q : κ → Field}

theorem transportEnergyO (a : ι → Vec → ℝ) (Q : κ → Field) (p : Vec) :
    transportEnergy a =O[𝓝 p] energy a Q := by
  apply isBigO_of_le
  intro x
  simp only [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _ _),
    abs_of_nonneg (transportEnergy_nonneg _ _)]
  exact transportEnergy_le _ _ _

theorem fieldEnergyO (a : ι → Vec → ℝ) (Q : κ → Field) (p : Vec) (k : κ) :
    fieldEnergy (Q k) =O[𝓝 p] energy a Q := by
  apply isBigO_of_le
  intro x
  simp only [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _ _),
    abs_of_nonneg (fieldEnergy_nonneg _ _)]
  exact (Finset.single_le_sum (f := fun i => fieldEnergy (Q i) x)
    (fun _ _ => fieldEnergy_nonneg _ _) (Finset.mem_univ k)).trans (waveEnergy_le a Q x)

theorem fluxO (a : ι → Vec → ℝ) (Q : κ → Field) (p : Vec) (k : κ) (i : Fin 3) :
    flux (Q k) i =O[𝓝 p] energy a Q := by
  have h (j : Fin 3) := productO (energy_nonneg a Q) (waveO a Q p k 0 j.succ)
    (waveO a Q p k i.succ j.succ)
  exact (sumO h).const_mul_left _

theorem currentO (U : Vec) (a : ι → Vec → ℝ) (Q : κ → Field) (hf : ContDiffAt ℝ 1 F p) :
    current U F a Q =O[𝓝 p] energy a Q := by
  have h (k : κ) (i : Fin 3) :=
    Oscale (fluxO a Q p k i) (column_c1 hf i.succ).continuousAt
  have h' (k : κ) : fieldCurrent F (Q k) =O[𝓝 p] energy a Q :=
    (Oscale (fieldEnergyO a Q p k) (column_c1 hf 0).continuousAt).add (sumO (h k))
  exact (Oscale (transportEnergyO a Q p) continuousAt_const).add (sumO h')

namespace Dynamics
variable (h : Dynamics U p F a Q)
include h

theorem nearby_a : ∀ᶠ x in 𝓝 p, ∀ i, ContDiffAt ℝ 1 (a i) x :=
  eventually_all.mpr fun i => (h.areg i).eventually (by norm_num)

theorem nearby_q : ∀ᶠ x in 𝓝 p, ∀ k i j, ContDiffAt ℝ 1 (Q k i j) x :=
  eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h.qreg k i j).eventually (by norm_num)

theorem transported : D U (transportEnergy a) =O[𝓝 p] energy a Q := by
  have he i := productO (energy_nonneg a Q) (transportO a Q p i) (h.rate i)
  apply ((sumO he).const_mul_left 2).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby_a] with x hx
  exact (D_transportEnergy U hx).symm

theorem balance (k : κ) : fieldRate F (Q k) =O[𝓝 p] energy a Q := by
  have he (j : Fin 3) := productO (energy_nonneg a Q)
    (waveO a Q p k 0 j.succ) (h.div k j)
  have hb (i j : Fin 3) := productO (energy_nonneg a Q)
    (waveO a Q p k i.succ j.succ) (h.cyc k i j)
  apply (((sumO he).const_mul_left 4).add
    ((sumO fun i => sumO (hb i)).const_mul_left 2)).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby_q] with x hx
  exact (field_identity F (hx k) (h.alt k)).symm

theorem field_div (k : κ) : divergence (fieldCurrent F (Q k)) =O[𝓝 p] energy a Q := by
  have hc (i) := divergence_cont (column_c1 h.reg i)
  have he := coeffO (hc 0) (fieldEnergyO a Q p k)
  have hi (i : Fin 3) := coeffO (hc i.succ) (fluxO a Q p k i)
  apply (((h.balance k).add he).add (sumO hi)).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby_q,h.reg.eventually (by norm_num)] with x hx hf
  simp only [fieldCurrent_div hf (hx k),mul_comm]

theorem divergenceO : divergence (current U F a Q) =O[𝓝 p] energy a Q := by
  apply (h.transported.add (sumO h.field_div)).congr' _ EventuallyEq.rfl
  filter_upwards [h.nearby_a,h.nearby_q,h.reg.eventually (by norm_num)] with x ha hq hf
  exact (current_div U hf ha hq).symm

end Dynamics
end Vacuum.Global.Restart
