module

public import Vacuum.Geometry.IncomingLimits
public import Vacuum.Geometry.MarkedMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Pointwise recovery of the affine torsion and the conjugate expansion
from the same conformal data. All angular equations are compared locally
on the open marked domain. Their boundary terms vanish at the vertex.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Set Filter
open scoped Topology

theorem weighted_transport_unique {w f g q b : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hp : w t ≠ 0)
    (hw : ∀ s ∈ Ioc 0 t, HasDerivAt w (b s * w s) s)
    (hf : ∀ s ∈ Ioc 0 t, HasDerivAt f (q s - b s * f s) s)
    (hg : ∀ s ∈ Ioc 0 t, HasDerivAt g (q s - b s * g s) s)
    (h₀ : Tendsto (fun s => w s * (f s - g s)) (𝓝[>] 0) (𝓝 0)) :
    f t = g t := by
  have h (s : ℝ) (hs : s ∈ Ioc 0 t) :
      HasDerivAt (fun r => w r * (f r - g r)) 0 s := by
    convert (hw s hs).fun_mul ((hf s hs).fun_sub (hg s hs)) using 1
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (constant_from_tip (f := fun s => w s * (f s - g s)) ht h h₀)).resolve_left hp)

theorem area_weight_zero {φ f : ℝ → ℝ} {b c : ℝ}
    (hφ : Tendsto (fun s => φ s / s) (𝓝[>] 0) (𝓝 b))
    (hf : Tendsto (fun s => s * f s) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s => φ s ^ 2 * f s) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hid.mul ((hφ.pow 2).mul hf)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have := (show 0 < s from hs).ne'
  field_simp

namespace Launch.MarkedAgreement

variable {M M' : Lorentz} {C : Launch M} {C' : Launch M'}
    {a : Fin 2 → Label} {U : Set Pars} {p : Pars} {t : ℝ} {y : Label}
    (e : MarkedAgreement C C' a U)
include e

local notation "ang" => (angular ∘ a)
local notation "G" => C.gamma a
local notation "G'" => C'.gamma a
local notation "H" => C.direct a
local notation "H'" => C'.direct a
local notation "Z" => C.zeta a
local notation "Z'" => C'.zeta a

theorem local_D_eq {F F' : Pars → ℝ} (hp : p ∈ U)
    (h : ∀ q ∈ U, F q = F' q) (v : Pars) : D v F p = D v F' p :=
  D_congr ((e.open_set.eventually_mem hp).mono h) v

theorem lower_eq (hp : p ∈ U) (i j m : Fin 2) :
    cutLower ang G i j m p = cutLower ang G' i j m p := by
  have h (r s : Fin 2) (v : Pars) :
      D v (fun q => G q r s) p = D v (fun q => G' q r s) p :=
    e.local_D_eq hp (fun _ hq => congrFun (congrFun (e.gamma_eq hq) r) s) v
  rw [cutLower, cutLower, h, h, h]

theorem christoffel_eq (hp : p ∈ U) (i j m : Fin 2) :
    cutΓ ang G i j m p = cutΓ ang G' i j m p := by
  simp only [cutΓ, e.lower_eq hp, e.gamma_eq hp]

theorem second_deriv_eq (hp : p ∈ U) (i j m : Fin 2) :
    cutD2 ang G H i j m p = cutD2 ang G' H' i j m p := by
  have h : D (ang i) (fun q => H q j m) p = D (ang i) (fun q => H' q j m) p :=
    e.local_D_eq hp (fun _ hq => congrFun (congrFun (e.direct_eq hq) j) m) _
  simp only [cutD2, h, e.christoffel_eq hp, e.direct_eq hp]

theorem torsionSource_eq (hp : p ∈ U) (i : Fin 2) :
    torsionSource ang G H i p = torsionSource ang G' H' i p := by
  simp only [torsionSource, e.second_deriv_eq hp, e.gamma_eq hp]

theorem zeta_eq (hp : p ∈ U) (i : Fin 2) : Z i p = Z' i p := by
  obtain ⟨t,y⟩ := p
  have l := e.left (t,y) hp
  have r := e.right (t,y) hp
  have hq : 0 < (C.directionMetric a y).det := e.immersed (t,y) hp
  have hq' : 0 < (C'.directionMetric a y).det := by
    rw [← show C.directionMetric a y = C'.directionMetric a y from e.direction_eq (p := (t,y)) hp]
    exact hq
  have hs (s : ℝ) (hs : s ∈ Ioc 0 t) : (s,y) ∈ U := e.radial_down (t,y) hp s hs
  refine weighted_transport_unique
    (w := fun s => area (G (s,y))^2) (f := Z i ∘ ray y) (g := Z' i ∘ ray y)
    (q := fun s => torsionSource ang G H i (s,y)) (b := C.expansion a ∘ ray y)
    l.1.1 (pow_ne_zero 2 (area_pos l.2.2).ne') ?_ ?_ ?_ ?_
  · exact fun s h => (e.left _ (hs s h)).area_deriv
  · exact fun s h => ((e.left _ (hs s h)).constraints e.vac).2.1 i
  · intro s h
    change HasDerivAt _ (torsionSource ang G H i (s,y) - C.expansion a (s,y) * Z' i (s,y)) s
    rw [e.torsionSource_eq (hs s h), e.expansion_eq (hs s h)]
    exact ((e.right _ (hs s h)).constraints e.vac').2.1 i
  · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact area_weight_zero (C.area_ratio_sky a l.2.1) (hid.mul
      ((C.zeta_limit l.2.1 hq i).sub (C'.zeta_limit r.2.1 hq' i)))

theorem cutD1_eq (hp : p ∈ U) (i j : Fin 2) : cutD1 ang G Z i j p = cutD1 ang G' Z' i j p := by
  have h : D (ang i) (Z j) p = D (ang i) (Z' j) p :=
    e.local_D_eq hp (fun _ hq => e.zeta_eq hq j) _
  simp only [cutD1, h, e.christoffel_eq hp, e.zeta_eq hp]

theorem gauss_eq (hp : p ∈ U) : gauss ang G p = gauss ang G' p := by
  have h (i j m : Fin 2) (v : Pars) : D v (cutLower ang G i j m) p =
      D v (cutLower ang G' i j m) p :=
    e.local_D_eq hp (fun _ hq => e.lower_eq hq i j m) v
  simp only [gauss, cutRm, h, e.lower_eq hp, e.christoffel_eq hp, e.gamma_eq hp]

theorem covectorSquare_eq (hp : p ∈ U) : covectorSquare Z p = covectorSquare Z' p :=
  Matrix.ext fun i j => by rw [covectorSquare, covectorSquare, e.zeta_eq hp, e.zeta_eq hp]

theorem symmetricD_eq (hp : p ∈ U) : symmetricD ang G Z p = symmetricD ang G' Z' p :=
  Matrix.ext fun i j => by rw [symmetricD, symmetricD, e.cutD1_eq hp, e.cutD1_eq hp]

theorem divergence_eq (hp : p ∈ U) :
    cutDivergence ang G Z p = cutDivergence ang G' Z' p := by
  simp only [cutDivergence, e.cutD1_eq hp, e.gamma_eq hp]

theorem otherExpansion_eq (hp : p ∈ U) :
    C.otherExpansion a p = C'.otherExpansion a p := by
  obtain ⟨t,y⟩ := p
  have l := e.left (t,y) hp
  have r := e.right (t,y) hp
  have hq : 0 < (C.directionMetric a y).det := e.immersed (t,y) hp
  have hq' : 0 < (C'.directionMetric a y).det := by
    rw [← show C.directionMetric a y = C'.directionMetric a y from e.direction_eq (p := (t,y)) hp]
    exact hq
  have hs (s : ℝ) (hs : s ∈ Ioc 0 t) : (s,y) ∈ U := e.radial_down (t,y) hp s hs
  let F := fun s => -2 * gauss ang G (s,y) - 2 * cutDivergence ang G Z (s,y) +
    2 * covectorNormSq G Z (s,y)
  refine weighted_transport_unique
    (w := fun s => area (G (s,y))^2) (f := C.otherExpansion a ∘ ray y)
    (g := C'.otherExpansion a ∘ ray y) (q := F) (b := C.expansion a ∘ ray y)
    l.1.1 (pow_ne_zero 2 (area_pos l.2.2).ne') ?_ ?_ ?_ ?_
  · exact fun s h => (e.left _ (hs s h)).area_deriv
  · exact fun s h => ((e.left _ (hs s h)).constraints e.vac).2.2.2
  · intro s h
    have hu := hs s h
    change HasDerivAt _ (F s - C.expansion a (s,y) * C'.otherExpansion a (s,y)) s
    unfold F
    rw [e.gauss_eq hu, e.divergence_eq hu, e.expansion_eq hu, covectorNormSq,
      e.covectorSquare_eq hu, e.gamma_eq hu]
    exact ((e.right _ hu).constraints e.vac').2.2.2
  · apply area_weight_zero (C.area_ratio_sky a l.2.1) (c := -2 - (-2:ℝ))
    simp only [mul_sub]
    exact (C.otherExpansion_limit l.2.1 hq).sub (C'.otherExpansion_limit r.2.1 hq')

end Launch.MarkedAgreement
end Vacuum.Geometry
