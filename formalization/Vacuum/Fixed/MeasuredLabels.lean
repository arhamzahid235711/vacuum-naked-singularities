module

public import Vacuum.Fixed.TransportBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trial hypotheses in the measured angular coordinates

The angle budget now measures the inverse height in supremum norm
and its square in the order-k scalar norm. No transport estimate for
a prescribed field, finite or infinite, is a premise.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Fixed
open Zonal Zonal.Change

structure LabelData (k n : ℕ) (F : Inputs → Cap) (U : Cuts) (G : Expansions)
    (Y : Axes) (z : Coeff) (r d : ℝ) : Prop where
  cuts : TrialCuts k F U G z r d
  common : ∀ x ∈ domain z r d, (Y x).OnCut (U x)
  metric : ∀ x ∈ domain z r d, MetricControl k n (Y x).g (F x).metricError
  scalar : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).g.φ p.2) (domain z r d ×ˢ heights)
  height : ContinuousOn (fun p : Inputs × ℝ => (Y p.1).r.F p.2) (domain z r d ×ˢ heights)
  inverse : ∀ x ∈ domain z r d, ∃ a : Axis k, a.d ≤ (F x).angleError ∧
    InverseAt k a (Y x).r (F x).charts.back
  equivariant : ∀ x ∈ domain z r d, (Y x).r.Equivariant
  drift : ∀ x ∈ domain z r d, (Y x).p.Regular
  field : ∀ v c, inputs v c ∈ domain z r d → Target k v (Y (inputs v c)).z

def withLabels (K : ℝ) (F : Inputs → Cap) (x : Inputs) : Cap :=
  {F x with angleError := K * (F x).angleError}

variable {k l : ℕ} {F : Inputs → Cap} {U : Cuts} {G : Expansions} {Y : Axes}
    {z : Coeff} {r d ε K : ℝ}

theorem LabelData.angular (h : LabelData k (l/2) F U G Y (ε • z) r d)
    (hb : Budget k l z K) (he : 0 ≤ ε) :
    AngularData k (l/2) (withLabels K F) U G Y (ε • z) r d ((1+‖z‖)*ε) := by
  refine ⟨⟨h.cuts.trial,h.cuts.recording,h.cuts.stability⟩,h.common,h.metric,
    h.scalar,h.height,?_,?_,?_,h.equivariant,h.drift,h.field⟩
  · intro x hx
    obtain ⟨a,_,ha⟩ := h.inverse x hx
    exact ha.transport
  · intro x hx
    obtain ⟨a,hd,ha⟩ := h.inverse x hx
    have ht := hb.labels _ _ _ ha
    have hw := mul_le_mul_of_nonneg_left hd hb.pos.le
    obtain ⟨b,hb',h₁,h₂⟩ := ht.angles
    exact ⟨ht.labels,⟨b,hb',h₁,h₂.trans hw⟩,fun v => (ht.anglesL v).trans
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _))⟩
  intro x hx
  obtain ⟨a,hd,ha⟩ := h.inverse x hx
  have hw := mul_le_mul_of_nonneg_left hd hb.pos.le
  exact le_trans (hb.high a _ (F x).charts ha _ he)
    (mul_le_mul_of_nonneg_right hw (by positivity))

theorem RayLimits.labels {H : Family} (h : RayLimits H z r) (hK : 0 < K) :
    RayLimits (fun d ε => withLabels K (H d ε)) z r := by
  refine ⟨h.expansion,?_⟩
  filter_upwards [h.angles] with d hd
  intro b hb
  filter_upwards [hd (b/K) (div_pos hb hK)] with ε he
  intro x hx
  exact (le_div_iff₀' hK).mp (he x hx)

end Vacuum.Fixed
