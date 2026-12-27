module

public import Vacuum.Repair.MixedFormula

/-!
# Uniform linear control of every mixed jet by spatial jets of the same order
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open MeasureTheory
namespace Wave

variable {ι : Type*} [Fintype ι] {r T R : ℝ} {p : Space} {z : Event}
    {U V : Column ι} {f : State ι → ℝ}

theorem mixed_coeff (L : Law ι r) (hf : Coeff r f) (w : List Axis) :
    ∃ C ≥ (0:ℝ), ∀ T p R U V, Solves L T p R U → Solves L T p R V →
      (∀ z ∈ cyl T p R, Level w.length r U z) →
      (∀ z ∈ cyl T p R, Level w.length r V z) →
      ∀ z ∈ cyl T p R, ∀ e ≥ 0, Gap w.length e U V z →
        |iter w (f ∘ evaluate U) z - iter w (f ∘ evaluate V) z| ≤ C * e := by
  induction w using List.reverseRecOn generalizing ι with
  | nil =>
    obtain ⟨C,hC,hc⟩ := hf.lip
    refine ⟨C,hC,fun _ _ _ _ _ h g _ _ z hz _ he hd => ?_⟩
    exact (hc _ _ (h.ball z hz) (g.ball z hz)).trans
      (mul_le_mul_of_nonneg_left (hd.state he) hC)
  | append_singleton w d ih =>
    obtain ⟨C,hC,hc⟩ := ih L.tangent (L.chain_regular hf d)
    refine ⟨C,hC,fun T p R U V h g hu hv z hz e he hd => ?_⟩
    simp only [List.length_append,List.length_singleton] at hu hv hd
    rw [h.iter_chain hz hf,g.iter_chain hz hf]
    exact hc T p R _ _ (h.step hu) (g.step hv) (fun z hz => (hu z hz).step)
      (fun z hz => (hv z hz).step) z hz e he hd.step

def Mixed (m : ℕ) (a : ℝ) (U : Column ι) (z : Event) : Prop :=
  ∀ i (w : List Axis), w.length ≤ m → |iter w (U i) z| ≤ a

def MixedGap (m : ℕ) (a : ℝ) (U V : Column ι) (z : Event) : Prop :=
  ∀ i (w : List Axis), w.length ≤ m → |iter w (U i) z - iter w (V i) z| ≤ a

theorem mixed_gap (L : Law ι r) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ T p R U V, Solves L T p R U → Solves L T p R V →
      (∀ z ∈ cyl T p R, Level m r U z) → (∀ z ∈ cyl T p R, Level m r V z) →
      ∀ z ∈ cyl T p R, ∀ e ≥ 0, Gap m e U V z → MixedGap m (C*e) U V z := by
  classical
  let S := (List.finite_length_le Axis m).toFinset
  choose K hK hk using (fun i w => mixed_coeff L (Coeff.read r i) w)
  let C := ∑ i, ∑ w ∈ S, K i w
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ => hK i w
  refine ⟨1+C,by positivity,fun T p R U V h g hu hv z hz e he hd i w hw => ?_⟩
  have hb := hk i w T p R U V h g (fun y hy => (hu y hy).mono hw le_rfl)
    (fun y hy => (hv y hy).mono hw le_rfl) z hz e he (hd.mono hw le_rfl)
  have hw' : w ∈ S := by simpa [S]
  have hk' : K i w ≤ C := (Finset.single_le_sum (f:=K i)
    (fun w _ => hK i w) hw').trans
      (Finset.single_le_sum (f:=fun j => ∑ v ∈ S, K j v)
        (fun j _ => Finset.sum_nonneg fun v _ => hK j v) (Finset.mem_univ i))
  exact hb.trans (mul_le_mul_of_nonneg_right (hk'.trans (le_add_of_nonneg_left zero_le_one)) he)

lemma iter_zero (w : List Axis) : iter w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [iter,ih]
    funext z
    simp [del]

theorem mixed_size (L : Law ι r) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ T p R U, Solves L T p R U → (∀ z ∈ cyl T p R, Level m r U z) →
      ∀ z ∈ cyl T p R, ∀ e ≥ 0, Level m e U z → Mixed m (C*e) U z := by
  obtain ⟨C,hC,hc⟩ := mixed_gap L m
  have hp := L.radius.le
  have zero (y : Event) (i : ι) (w : Word) : piece w ((0 : Column ι) i) y = 0 := by
    change jet w 0 y.2 = 0
    simp
  have h₀ (y : Event) : Level m r (0 : Column ι) y :=
    fun i w _ => by rw [zero,abs_zero]; exact hp
  refine ⟨C,hC,fun T p R U h hu z hz e he hd i w hw => ?_⟩
  have hg : Gap m e U 0 z := by
    intro j v hv
    rw [zero,sub_zero]
    exact hd _ _ hv
  have hh := hc _ _ _ _ _ h (Solves.flat L ..) hu (fun y _ => h₀ y) z hz e he hg i w hw
  simpa only [Pi.zero_apply,iter_zero,sub_zero] using hh


end Wave
end Vacuum.Repair
