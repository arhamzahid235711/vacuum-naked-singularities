module

public import Vacuum.Fixed.ScalarSpace
public import Mathlib.Topology.MetricSpace.Algebra

/-!
# Products of finite Legendre expansions

The input modes are always truncated before evaluating a local
product. Uniform convergence on the closed meridian identifies
the limit with the classical expression in both jets.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed.Zonal

abbrev Truncation := Finset ℕ → ℝ → ℝ

structure Approx (F : Truncation) (f : ℝ → ℝ) : Prop where
  value : ContinuousOn f heights
  cont : ∀ s, ContinuousOn (F s) heights
  limit : TendstoUniformlyOn F f atTop heights

def partialSeries (m j : ℕ) (v : Coeff) (s : Finset ℕ) (t : ℝ) :=
  ∑ i ∈ s, term m j v i t

variable {F G : Truncation} {f g : ℝ → ℝ} {m j : ℕ} {v : Coeff}

theorem Approx.const (h : ContinuousOn f heights) : Approx (fun _ => f) f := by
  refine ⟨h,fun _ => h,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa using hε

theorem Approx.congr (h : Approx F f) (hF : ∀ s, EqOn (F s) (G s) heights) :
    Approx G f :=
  ⟨h.value,fun s => (h.cont s).congr (hF s).symm,h.limit.congr (Eventually.of_forall hF)⟩

theorem Approx.congr_value (h : Approx F f) (he : EqOn f g heights) :
    Approx F g :=
  ⟨h.value.congr he.symm,h.cont,h.limit.congr_right he⟩

theorem Approx.add (h : Approx F f) (u : Approx G g) :
    Approx (fun s t => F s t + G s t) (fun t => f t + g t) :=
  ⟨h.value.add u.value,fun s => (h.cont s).add (u.cont s),h.limit.add u.limit⟩

theorem Approx.sub (h : Approx F f) (u : Approx G g) :
    Approx (fun s t => F s t - G s t) (fun t => f t - g t) :=
  ⟨h.value.sub u.value,fun s => (h.cont s).sub (u.cont s),h.limit.sub u.limit⟩

theorem Approx.mul (h : Approx F f) (u : Approx G g) :
    Approx (fun s t => F s t * G s t) (fun t => f t * g t) := by
  refine ⟨h.value.mul u.value,fun s => (h.cont s).mul (u.cont s),?_⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (h.limit.tendstoLocallyUniformlyOn.mul₀ u.limit.tendstoLocallyUniformlyOn h.value u.value)

theorem approx_series (hm : 2*j+3 ≤ m) (v : Coeff) :
    Approx (partialSeries m j v) (series m j v) :=
  ⟨series_cont hm v,fun s => continuousOn_finsetSum s (fun _ _ => term_cont _ _ _ _),
    series_limit hm v⟩

theorem Represents.approx (h : Represents m v f) (hm : 3 ≤ m)
    (hf : ContinuousOn f heights) (hi : Invariant f) : Approx (partialSeries m 0 v) f :=
  (approx_series hm v).congr_value (h.recover hm hf hi).symm

end Vacuum.Fixed.Zonal
