module

public import Vacuum.Geometry.WedgePiola
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
The Gauss formula on a triangular or trapezoidal optical strip.
Both metrics and the fields need only be defined on their own
physical strip. No regular extension to a surrounding rectangle
is required.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry.Wedge

open Set MeasureTheory Filter

variable (r : Wedge) (M : Lorentz) (X : Vec → Vec) (a b : Vec)

def face (i : Fin 4) (t : ℝ) : ℝ :=
  ∫ y : Fin 3 → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    r.piola (M.densitize X) (i.insertNth (α := fun _ => ℝ) t y) i

def change (i : Fin 4) := r.face M X a b i (b i) - r.face M X a b i (a i)

def net := ∑ i, r.change M X a b i

def sides := r.change M X a b 1 + r.change M X a b 2 + r.change M X a b 3

theorem split : r.net M X a b = r.change M X a b 0 + r.sides M X a b := by
  simp only [net,sides,Fin.sum_univ_four,add_assoc]

theorem front : r.face M X a b 0 0 = M.faceFlux X a b 0 0 := by
  unfold face Lorentz.faceFlux
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  exact r.piola_front _ (by simp)

structure Regular : Prop where
  range : r.Range a b
  side : b 0 ≤ 0 ∨ 0 ≤ a 0
  domain : r.strip a b ⊆ M.domain
  cont : ContinuousOn X (r.strip a b)
  diff : ∀ x ∈ r.strip a b, x 0 ≠ 0 → DifferentiableAt ℝ X x
  integrable : Integrable (M.divergence X) (M.volumeOn (r.strip a b))

variable {r M X a b}

theorem Regular.gauss (h : r.Regular M X a b) :
    ∫ x, M.divergence X x ∂M.volumeOn (r.strip a b) = r.net M X a b := by
  let Y := r.piola (M.densitize X)
  let d := fun x => ∑ i : Fin 4, fderiv ℝ Y x (Pi.single i 1) i
  have he : ∀ x ∈ middle a b, x 0 ≠ 0 →
      DifferentiableAt ℝ (M.densitize X) (r.map x) := by
    intro x hx hn
    have hm : r.map x ∈ r.strip a b := mem_image_of_mem r.map hx.1
    exact M.densitize_diff (h.domain hm) (h.diff _ hm (mul_ne_zero hn (h.range.pos hx).ne'))
  have hu : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ middle a b := by
    rw [Measure.restrict_congr_set (middle_eq a b)]
    exact ae_restrict_mem (middle_measurable a b)
  have hd : (fun x => r.width x *
      (M.volumeDensity (r.map x) * M.divergence X (r.map x))) =ᵐ[volume.restrict (Icc a b)] d := by
    filter_upwards [hu,ae_restrict_of_ae (μ:=volume) (s:=Icc a b) (away 0 0)] with x hx hn
    have hm : r.map x ∈ r.strip a b := mem_image_of_mem r.map hx.1
    rw [← M.volume_divergence (h.domain hm)
      (h.diff _ hm (mul_ne_zero hn (h.range.pos hx).ne')),← r.piola_div (he x hx hn)]
    have hy : DifferentiableAt ℝ Y x := r.piola_diff (he x hx hn)
    change coordinateDiv Y x = d x
    simp only [coordinateDiv,D_component _ _ hy]
    rfl
  have hs := (r.strip_compact a b).measurableSet
  have hi := ((h.range.integrable _).mp
    ((M.physical_integrable hs h.domain).mp h.integrable)).congr hd
  rw [M.physical_integral hs h.domain,h.range.integral,integral_congr_ae hd]
  apply integral_divergence_of_hasFDerivAt_off_countable (n:=3) a b h.range.ordered
    Y (fderiv ℝ Y) ∅ countable_empty
    (r.piola_cont ((M.volumeContinuous h.domain).smul h.cont)) _ hi
  intro x hx
  have hxb (i : Fin 4) := mem_pi.mp hx.1 i (mem_univ i)
  have hxm : x ∈ middle a b :=
    ⟨⟨fun i => (hxb i).1.le,fun i => (hxb i).2.le⟩,hxb 1⟩
  refine (r.piola_diff (he x hxm ?_)).hasFDerivAt
  rcases h.side with hn|hp
  · exact ((hxb 0).2.trans_le hn).ne
  · exact (hp.trans_lt (hxb 0).1).ne'

variable {q : Wedge} {N : Lorentz} {Y : Vec → Vec} {c d : Vec}

theorem signed (h : Lorentz.FrontMatch M N X Y a b c d)
    (hl : r.Regular M X a b) (hr : q.Regular N Y c d) :
    (∫ x, M.divergence X x ∂M.volumeOn (r.strip a b)) +
      (∫ x, N.divergence Y x ∂N.volumeOn (q.strip c d)) =
        q.face N Y c d 0 (d 0) - r.face M X a b 0 (a 0) +
        r.sides M X a b + q.sides N Y c d := by
  have he := h.cancel
  rw [h.left,h.right] at he
  rw [hl.gauss,hr.gauss,split,split,change,change,h.left,h.right,front,front,he]
  abel

end Vacuum.Geometry.Wedge
