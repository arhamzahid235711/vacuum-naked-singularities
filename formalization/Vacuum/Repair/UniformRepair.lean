module

public import Vacuum.Repair.Realized

/-!
# Uniform spacelike repair and vacuum launch theorem for every puncture radius
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {B L a e d α : ℝ} {n : ℕ} {D A : Data}
    {F : Lorentz} {G : ℝ → Space → Lorentz}

lemma Cluster.core_retained (h : Cluster n B a L e A F G) (hB : 1 ≤ B)
    {z : Event} (ht : |z.1| ≤ 20*B) (hx : ‖z.2‖ ≤ 100*B) :
    pack z ∈ F.domain :=
  h.core.retained (by linarith) (by linarith) ht hx

lemma Cluster.shell_retained (h : Cluster n B a L e A F G)
    {r : ℝ} (hr : a ≤ r) (hr' : r < L/2) {p : Space} (hp : ‖p‖ = 1)
    {z : Event} (ht : |z.1| ≤ 1/100) (hx : ‖z.2‖ ≤ 1/8) :
    pack z ∈ (G r p).domain :=
  (h.shell r hr hr' p hp).retained (by norm_num) (by norm_num) ht hx

theorem spacelike_cauchy (hn : 2 ≤ n) (hB : 1 ≤ B)
    (hα : 0 < α) (hα' : α < 1) (hd : 0 < d) (hd' : d < 1) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ ε₀ > (0:ℝ), ∃ V W : Data → Lorentz,
    ∀ L ε D, Raw (n+6) L ε D → ε ≤ ε₀ →
    ∀ a, 0 < a → a ≤ L/(4000*B) →
    ∃ A, SpatialRepair (n+6) α d a L (C*ε) D A ∧
      Cluster n B a L (K*ε) A (V (zoom a 0 A)) (fun r p => W (zoom r p A)) := by
  obtain ⟨δ,hδ,J,hJ,V,W,h⟩ := cluster hn hB
  obtain ⟨C,hC,s,hs,hp⟩ := spatial_repair (n+6) hα hα' hd hd'
  refine ⟨C,hC,J*C,mul_pos hJ hC,min s (δ/C),lt_min hs (div_pos hδ hC),V,W,?_⟩
  intro L ε D hD he a ha hL
  have hb := (le_div_iff₀ (show 0 < 4000*B by linarith)).mp hL
  have haL : a ≤ L := by nlinarith
  have haL' : a*(1000*B) ≤ L/2 := by linarith
  have hδ' : C*ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (he.trans (min_le_right ..))
  obtain ⟨A,hA⟩ := hp L ε D hD (he.trans (min_le_left ..)) a ha haL
  refine ⟨A,hA,?_⟩
  rw [mul_assoc J]
  exact h _ (mul_nonneg hC.le hD.size) hδ' _ _ _ _ _ _ hA ha haL'

end Einstein
end Vacuum.Repair
