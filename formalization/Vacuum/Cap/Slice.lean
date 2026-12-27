module

public import Vacuum.Cap.Patches
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Identification of derivatives on an ordinary coordinate patch
or on the foliation by fixed affine parameter. The distinction
matters at the front, where the full Fréchet derivative need not exist.
-/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Set Filter Topology

private theorem tail_derivative {U : Set Vec} {f : ℕ → Vec → ℝ} {F : Vec → ℝ}
    {d : ℕ → Vec → Covec} {G : Vec → Covec} {x : Vec} (hU : IsOpen U)
    (h : ∀ᶠ n in atTop, ∀ y ∈ U, HasFDerivAt (f n) (d n y) y)
    (hF : ∀ y ∈ U, Tendsto (fun n => f n y) atTop (𝓝 (F y)))
    (hG : TendstoLocallyUniformlyOn d G atTop U) (hx : x ∈ U) :
    HasFDerivAt F (G x) x := by
  have h' : ∀ᶠ p : ℕ × Vec in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      HasFDerivAt (f p.1) (d p.1 p.2) p.2 := by
    exact eventually_of_mem (Filter.prod_mem_prod h (hU.mem_nhds hx))
      fun p hp => hp.1 p.2 hp.2
  refine hasFDerivAt_of_tendstoUniformlyOnFilter ?_ h'
    (eventually_of_mem (hU.mem_nhds hx) hF)
  simpa [hU.nhdsWithin_eq hx] using tendstoLocallyUniformlyOn_iff_filter.mp hG x hx

def projection (edge : Bool) : Vec →L[ℝ] Vec :=
  if edge then ContinuousLinearMap.id ℝ Vec - (coord 0).smulRight (axis 0)
  else ContinuousLinearMap.id ℝ Vec

/-- In the edge case set the affine parameter equal to a constant.
On an ordinary patch use the identity. -/
def slice (edge : Bool) (r : ℝ) (x : Vec) : Vec :=
  projection edge x + (if edge then r else 0) • axis 0

theorem slice_false (r : ℝ) : slice false r = id := by
  ext x i
  simp [slice,projection]

@[simp] theorem slice_true_zero (x : Vec) (r : ℝ) : slice true r x 0 = r := by
  simp [slice,projection]

theorem slice_true_other (x : Vec) (r : ℝ) (i : Fin 4) (hi : i ≠ 0) :
    slice true r x i = x i := by simp [slice,projection,hi]

@[simp] theorem slice_self (edge : Bool) (x : Vec) : slice edge (x 0) x = x := by
  cases edge
  · rw [slice_false]; rfl
  · ext i
    by_cases hi : i = 0
    · subst i
      simp
    · exact slice_true_other _ _ _ hi

theorem slice_deriv (edge : Bool) (r : ℝ) (x : Vec) :
    HasFDerivAt (slice edge r) (projection edge) x :=
  (projection edge).hasFDerivAt.add_const _

theorem slice_cont (edge : Bool) (r : ℝ) : Continuous (slice edge r) :=
  continuous_iff_continuousAt.mpr fun x => (slice_deriv edge r x).continuousAt

/-- Gradient in the regular chart or of the restricted map. -/
def gradient (edge : Bool) (a : Fin 4 → ℝ) : Covec :=
  (if edge then (0 : ℝ) else a 0) • coord 0 +
    a 1 • coord 1 + a 2 • coord 2 + a 3 • coord 3

theorem gradient_axis {edge : Bool} (a : Fin 4 → ℝ) (i : Fin 4)
    (hi : edge = true → i ≠ 0) : gradient edge a (axis i) = a i := by
  cases edge <;> fin_cases i <;> simp_all [gradient]

theorem projection_covec (edge : Bool) (L : Covec) :
    L.comp (projection edge) = gradient edge (fun i => L (axis i)) := by
  ext x
  conv_lhs => rw [← vec_expand x]
  conv_rhs => rw [← vec_expand x]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  cases edge <;> fin_cases i <;> simp [gradient,projection]

private theorem gradient_limit {U : Set Vec} {f : ℕ → Vec → Fin 4 → ℝ}
    {g : Vec → Fin 4 → ℝ} {edge : Bool}
    (hg : ∀ i, (edge = true → i ≠ 0) →
      TendstoLocallyUniformlyOn (fun n x => f n x i) (fun x => g x i) atTop U) :
    TendstoLocallyUniformlyOn (fun n x => gradient edge (f n x))
      (fun x => gradient edge (g x)) atTop U := by
  have h (i : Fin 4) (hi : edge = true → i ≠ 0) :
      TendstoLocallyUniformlyOn (fun n x => f n x i • coord i)
        (fun x => g x i • coord i) atTop U :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (coord i)).uniformContinuous.comp_tendstoLocallyUniformlyOn
      (hg i hi)
  have h0 : TendstoLocallyUniformlyOn
      (fun n x => (if edge then (0 : ℝ) else f n x 0) • coord 0)
      (fun x => (if edge then (0 : ℝ) else g x 0) • coord 0) atTop U := by
    cases edge
    · exact h 0 (by simp)
    · refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
      refine ⟨Set.univ, univ_mem, ?_⟩
      simp [hε]
  exact ((h0.add (h 1 (by simp))).add (h 2 (by simp))).add (h 3 (by simp))

namespace Limits

variable {edge : Bool} {k : ℕ} {f : ℕ → Vec → ℝ} {U : Set Vec}
    {g : List (Fin 4) → Vec → ℝ} {w : List (Fin 4)}

theorem cont (h : Limits edge k f U g) (hw : Admits edge k w) :
    ContinuousOn (g w) U := by
  refine (h.tends w hw).continuousOn ?_
  exact ((h.bounds.diff hw).mono fun n hn x hx =>
    (hn x hx).continuousAt.continuousWithinAt).frequently

theorem moving (h : Limits edge k f U g) (hw : Admits edge k w)
    {x : Vec} (hx : x ∈ U) {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => jet w (f n) (y n)) atTop (𝓝 (g w x)) :=
  (h.tends w hw).tendsto_comp (h.cont hw x hx) hx
    (by simpa only [h.bounds.openSet.nhdsWithin_eq hx] using hy)

theorem derivative (h : Limits edge k f U g) (hw : Admits edge k w)
    (hk : w.length < k) {x : Vec} {r : ℝ} (hx : slice edge r x ∈ U) :
    HasFDerivAt (g w ∘ slice edge r)
      (gradient edge fun i => g (i :: w) (slice edge r x)) x := by
  let V := slice edge r ⁻¹' U
  let b (n : ℕ) (z : Vec) (i : Fin 4) := jet (i :: w) (f n) (slice edge r z)
  have hgrad : TendstoLocallyUniformlyOn (fun n z => gradient edge (b n z))
      (fun z => gradient edge fun i => g (i :: w) (slice edge r z)) atTop V := by
    apply gradient_limit
    intro i hi
    have hiw : Admits edge k (i :: w) :=
      ⟨hk, fun e => by simp [Ne.symm (hi e),hw.2 e]⟩
    exact (h.tends (i :: w) hiw).comp (slice edge r)
      (fun _ hz => hz) (slice_cont edge r).continuousOn
  refine tail_derivative (f := fun n => jet w (f n) ∘ slice edge r)
    (h.bounds.openSet.preimage (slice_cont edge r)) ?_
    (fun _ hz => (h.tends w hw).tendsto_at hz) hgrad hx
  filter_upwards [h.bounds.diff hw] with n hn z hz
  have hd := (hn (slice edge r z) hz).hasFDerivAt.comp z (slice_deriv edge r z)
  rw [projection_covec] at hd
  exact hd

end Limits

end Vacuum.Cap
