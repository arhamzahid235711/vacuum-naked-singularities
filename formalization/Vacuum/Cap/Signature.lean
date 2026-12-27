module

public import Vacuum.Cap.Columns
public import Vacuum.Geometry.SpinFrame
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The Gram relation survives the passage to the limit. The four
limiting vector fields form a basis automatically. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap

open Geometry Filter Topology

def orthogonal (E : Fin 4 → Vec) : Fin 4 → Vec :=
  ![(1/2 : ℝ) • (E 0 + E 1), (1/2 : ℝ) • (E 0 - E 1), E 2, E 3]

theorem orthogonal_gram {g : Bilinear} {E : Fin 4 → Vec}
    (h : ∀ i j, g (E i) (E j) = Spin.normalGram i j) (i j : Fin 4) :
    g (orthogonal E i) (orthogonal E j) = minkowski (axis i) (axis j) := by
  rw [minkowski_axis]
  fin_cases i <;> fin_cases j <;>
    norm_num [orthogonal, map_smul, map_add, map_sub, h, Spin.normalGram, Geometry.sign]

theorem gram_basis {g : Bilinear} {E : Fin 4 → Vec}
    (h : ∀ i j, g (E i) (E j) = minkowski (axis i) (axis j)) :
    ∃ e : Vec ≃L[ℝ] Vec, ∀ a b, g (e a) (e b) = minkowski a b := by
  let L := byColumns E
  have hL (a b : Vec) : g (L a) (L b) = minkowski a b := by
    rw [← vec_expand a, ← vec_expand b]
    simp [L, sum_apply, h]
  have hinj : Function.Injective L := by
    intro a b hab
    have he : minkowski a = minkowski b := by
      ext x
      rw [← hL, ← hL, hab]
    exact minkowskiEquiv.injective he
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv,hL⟩

/-- No convergence of derivatives of the normal frame is required for
signature. -/
theorem signature {g : ℕ → Bilinear} {G : Bilinear} {E : ℕ → Fin 4 → Vec}
    {e : Fin 4 → Vec} (hg : Tendsto g atTop (𝓝 G))
    (hE : ∀ i, Tendsto (fun n => E n i) atTop (𝓝 (e i)))
    (h : ∀ᶠ n in atTop, ∀ i j, g n (E n i) (E n j) = Spin.normalGram i j) :
    ∃ L : Vec ≃L[ℝ] Vec, ∀ a b, G (L a) (L b) = minkowski a b := by
  refine gram_basis (orthogonal_gram (E := e) ?_)
  intro i j
  exact tendsto_nhds_unique (eval_limit (eval_limit hg (hE i)) (hE j))
    (tendsto_const_nhds.congr' (h.mono fun n hn => (hn i j).symm))

/-- On the regular central chart it suffices to have bounded normalized
frames, without a choice of a converging frame gauge. -/
theorem signature_bounded {g : ℕ → Bilinear} {G : Bilinear}
    (hg : Tendsto g atTop (𝓝 G)) {A : ℝ}
    (h : ∀ᶠ n in atTop, ∃ E : Fin 4 → Vec, (∀ i, ‖E i‖ ≤ A) ∧
       ∀ i j, g n (E i) (E j) = Spin.normalGram i j) :
    ∃ L : Vec ≃L[ℝ] Vec, ∀ a b, G (L a) (L b) = minkowski a b := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose E hE hG using fun n => hN (n+N) (Nat.le_add_left N n)
  have hc : IsCompact (Set.univ.pi (fun _ : Fin 4 => Metric.closedBall (0 : Vec) A)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨e,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (x := E)
    (fun n i _ => by simpa using hE n i)
  refine signature (E := E ∘ σ) (e := e)
    (hg.comp ((tendsto_add_atTop_nat N).comp hσ.tendsto_atTop))
    (tendsto_pi_nhds.mp hlim) ?_
  exact .of_forall fun n => hG (σ n)

end Vacuum.Cap
