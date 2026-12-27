import Vacuum.Repair.UniformRepair
import Vacuum.Geometry.CollarFlux
open Vacuum Vacuum.Geometry Vacuum.Repair Vacuum.Repair.Einstein

#print axioms Vacuum.Repair.Einstein.spacelike_cauchy

example {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∃ ε₀ > (0:ℝ), ∃ V W : Data → Lorentz,
    ∀ L ε D, Raw 314 L ε D → ε ≤ ε₀ →
    ∀ a, 0 < a → a ≤ L/(4000*B) →
    ∃ A, SpatialRepair 314 (1/2) (1/2) a L (C*ε) D A ∧
      Cluster 308 B a L (K*ε) A (V (zoom a 0 A)) (fun r p => W (zoom r p A)) :=
  spacelike_cauchy (n:=308) (by norm_num) hB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {B a L e : ℝ} {A : Data} {F : Lorentz} {G : ℝ → Space → Lorentz}
    (h : Cluster 308 B a L e A F G) (hB : 1 ≤ B) {z : Wave.Event}
    (ht : |z.1| ≤ 20*B) (hx : ‖z.2‖ ≤ 100*B) : Jets 311 e F Lorentz.flat (pack z) :=
  h.core.estimates _ (h.core_retained hB ht hx)

example {B a L e : ℝ} {A : Data} {F : Lorentz} {G : ℝ → Space → Lorentz}
    (h : Cluster 308 B a L e A F G)
    {r : ℝ} (hr : a ≤ r) (hr' : r < L/2) {p : Space} (hp : ‖p‖ = 1)
    {z : Wave.Event} (ht : |z.1| ≤ 1/100) (hx : ‖z.2‖ ≤ 1/8) :
    Jets 311 e (G r p) Lorentz.flat (pack z) :=
  (h.shell _ hr hr' _ hp).estimates _ (h.shell_retained hr hr' hp ht hx)
