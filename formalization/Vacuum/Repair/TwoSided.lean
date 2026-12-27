module

public import Vacuum.Repair.LinearPatch

/-!
# Time reflection and the exact double cone of dependence
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

def reflect (z : Event) : Event := (-z.1,z.2)

def backwards (F : Spacetime) := F ∘ reflect

variable {ι : Type*} [Fintype ι] {M c T R t : ℝ} {p : Space}
    {A : Coefficients ι} {Y : Column ι} {z : Event}

def reverseColumn (Y : Column ι) : Column ι := fun i => backwards (Y i)

def reverseMatrix (A : Coefficients ι) : Coefficients ι := fun k i j => -backwards (A k i j)

lemma reflect_mem (hz : z ∈ cyl T p R) : reflect z ∈ cyl T p R :=
  ⟨by simpa [reflect] using hz.1,hz.2⟩

lemma Regular.back {F : Spacetime} (h : Regular T p R F) :
    Regular T p R (backwards F) :=
  fun z hz => (h _ (reflect_mem hz)).comp (f:=reflect) z
    (contDiffAt_fst.neg.prodMk contDiffAt_snd)

lemma td_backwards {F : Spacetime} (h : SmoothAt F (reflect z)) :
    td (backwards F) z = -td F (reflect z) := by
  have hh := (has_td h).comp (h := fun t => -t) z.1 (hasDerivAt_neg z.1)
  simpa [td,backwards,reflect,Function.comp_def] using hh.deriv

omit [Fintype ι] in
lemma sd_reverse (A : Coefficients ι) (k : Index) (i j : ι) (z : Event) :
    sd k (reverseMatrix A k i j) z = -sd k (A k i j) (reflect z) := by
  change fderiv ℝ (-atTime (A k i j) (-z.1)) z.2 (axis k) = _
  rw [fderiv_neg]
  rfl

lemma Signal.reverse (h : Signal c (coefficientsAt A (reflect z))) :
    Signal c (coefficientsAt (reverseMatrix A) z) := by
  intro y u
  simpa [moment,coefficientsAt,reverseMatrix,backwards,Finset.sum_neg_distrib] using h y u

lemma act_reverse (A : Coefficients ι) (Y : Column ι) (i : ι) (z : Event) :
    act (reverseMatrix A) (reverseColumn Y) i z = -act A Y i (reflect z) := by
  simp [act,reverseMatrix,reverseColumn,backwards,sd,reflect,Function.comp_def,
    Finset.sum_neg_distrib]
  rfl

namespace LinearPatch
variable (h : LinearPatch T p R c M A Y)
include h

theorem reverse : LinearPatch T p R c M (reverseMatrix A) (reverseColumn Y) := by
  refine ⟨fun i => (h.regular i).back,fun k i j z hz => ((h.principal k i j).back z hz).neg,
    fun z hz k i j => congrArg Neg.neg (h.symmetric _ (reflect_mem hz) k i j), h.speed,
    fun z hz => (h.signal _ (reflect_mem hz)).reverse, h.nonneg, ?_, ?_⟩
  · intro z hz k i j
    rw [sd_reverse,abs_neg]
    exact h.varying _ (reflect_mem hz) k i j
  intro z hz i
  change |td (backwards (Y i)) z - _| ≤ _
  rw [act_reverse,td_backwards (h.regular i _ (reflect_mem hz)),neg_sub_neg,abs_sub_comm]
  exact h.lower _ (reflect_mem hz) i

theorem unique (ht : |t| < T) {x : Space} (hx : ‖x-p‖ + c*|t| < R)
    (he : ∀ y, ‖y-p‖ < R → ∀ i, Y i (0,y) = 0) :
    ∀ i, Y i (t,x) = 0 := by
  rcases le_total 0 t with ht₀|ht₀
  · rw [abs_of_nonneg ht₀] at ht hx
    exact h.forward ht₀ ht hx he
  rw [abs_of_nonpos ht₀] at ht hx
  have hh := h.reverse.forward (neg_nonneg.mpr ht₀) ht hx
    (fun y hy i => by simpa [reverseColumn,backwards,reflect] using he y hy i)
  simpa [reverseColumn,backwards,reflect] using hh

end LinearPatch


end Wave
end Vacuum.Repair
