module

public import Vacuum.Flow.Split

/-!
# The singular part of the Hessian estimate in a fixed chart
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped NNReal

namespace Vacuum.Flow

universe u
variable {ι : Type*} {l : Filter ι} {X Y E V : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {S : Set X} {U : Set Y}
    {F G : ι → ℝ → X → E} {f g : ℝ → X → E} {n : ℕ}


open Band
variable {K : Set X} {S : Set Y} {T : Set (ℝ × X)} {σ r A : ℝ}
    {f : ℝ × X → E} {F : ι → ℝ × X → E}
    {u : ℝ × X → ℝ × Y} {U : ι → ℝ × X → ℝ × Y}
    {g : ℝ × Y → V} {G : ι → ℝ × Y → V}

def NormalBound (K : Set X) (A σ r : ℝ) (f : ℝ × X → E) :=
  ∀ z ∈ cylinder K, z.1 ≠ r → ‖transverse f z‖ ≤ A * dist z.1 r ^ (σ - 1)

structure NormalControl (l : Filter ι) (K : Set X) (A σ r : ℝ)
    (F : ι → ℝ × X → E) (f : ℝ × X → E) : Prop where
  nonneg : 0 ≤ A
  smooth : ∀ z ∈ cylinder K, z.1 ≠ r → ContDiffAt ℝ 2 f z
  bound : ∀ᶠ i in l, NormalBound K A σ r (F i)
  off : OffGraph l K (fun _ => r) (fun i => transverse (F i)) (transverse f)

theorem NormalControl.limit [NeBot l] (h : NormalControl l K A σ r F f) :
    NormalBound K A σ r f := by
  intro z hz hn
  have hd := (h.off _ (dist_pos.mpr hn)).tendsto_at (x := z) ⟨hz,le_rfl⟩
  exact le_of_tendsto hd.norm (h.bound.mono fun _ hi => hi z hz hn)

theorem NormalBound.full {R : ℝ} (h : NormalBound K A σ r f) (hv : Convex ℝ K)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : 0 < σ) (hs : σ ≤ 1) (ha : 0 ≤ A)
    (hc : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 f z)
    (hd : ∀ z ∈ cylinder K, z.1 ≠ r → ContDiffAt ℝ 2 f z)
    (hR : 0 ≤ R) (hm : ∀ z ∈ cylinder K, ‖mixed f z‖ ≤ R) :
    PowerBound K (A + 2*R) 0 σ (fun _ => r) (fderiv ℝ f) := by
  refine ⟨hv,by positivity,le_rfl,hp,hs,by simp,
    fun _ hz => ((hc _ hz).continuousAt_fderiv (by simp)).continuousWithinAt,
    fun _ hz hn => ((hd _ hz hn).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp),?_⟩
  intro z hz hn
  have hw : dist z.1 r ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1.1,hz.1.2,hr.1,hr.2]
  have he := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.mpr hn) hw
    (sub_nonpos.mpr hs)
  rw [add_mul]
  exact (split_derivative (hd z hz hn)).trans (add_le_add (h _ hz hn)
    ((mul_le_mul_of_nonneg_left (hm _ hz) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) he)))


def tangentialJet (f : ℝ × X → E) (t : ℝ) (x : X) := fderiv ℝ f (t,x)

theorem NormalControl.patch [NeBot l]
    (h : NormalControl l K A σ r F f) (hk : IsCompact K) (hv : Convex ℝ K)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : 0 < σ) (hs : σ ≤ 1)
    (hc : ∀ z ∈ cylinder K, ContDiffAt ℝ 1 f z)
    (hd : ∀ᶠ i in l, ∀ z ∈ cylinder K, ContDiffAt ℝ 2 (F i) z)
    (hl : TendstoUniformlyOn F f l (cylinder K))
    (hi : Icc (0:ℝ) 1 ⊆ Icc a b)
    (hj : Jets l a b K (n+1) (fun i => tangentialJet (F i)) (tangentialJet f)) :
    Patch l K 0 σ (fun _ _ => r) (fun _ => r) F f := by
  have hx : cylinder K ⊆ strip a b K := fun _ hz => ⟨hi hz.1,hz.2⟩
  have hu : TendstoUniformlyOn (fun i => mixed (F i)) (mixed f) l (cylinder K) := by
    have he := hj.lower.base.limit.mono hx
    refine (tendstoUniformlyOn_iff (α := Transverse X E) (F := fun i => mixed (F i))
      (f := mixed f)).mpr ?_
    intro ε hε
    filter_upwards [tendstoUniformlyOn_iff.mp he _ hε] with i hi z hz
    have hh := hi z hz
    rw [Prod.dist_eq] at hh
    exact (max_lt_iff.mp hh).2
  have hct : ContinuousOn (mixed f) (cylinder K) := hj.lower.base.ref.snd.mono hx
  obtain ⟨R,hR,hb,hB⟩ := range_bound (E := Transverse X E) (isCompact_Icc.prod hk) hct hu
  refine ⟨hc,A+2*R,fun _ _ => hr,Eventually.of_forall fun _ _ _ => hr,
    fun _ hz => (hc _ hz).differentiableAt (by simp),
    hd.mono (fun _ hi _ hz => (hi _ hz).of_le (by norm_num)),
    fun _ _ => hl.mono (fun _ hz => hz.1),hk,
    h.limit.full hv hr hp hs h.nonneg hc h.smooth hR.le hb,?_,?_,?_,?_,?_⟩
  · filter_upwards [hd,hB,h.bound] with i hi hb' hu
    exact hu.full hv hr hp hs h.nonneg (fun _ hz => (hi _ hz).of_le (by norm_num))
      (fun _ hz _ => hi _ hz) hR.le hb'
  · exact hd.mono fun _ hi _ hz => (hi _ hz).fderiv_right (by norm_num)
  · exact tendstoUniformlyOn_iff.mpr fun _ he => Eventually.of_forall fun _ _ _ => by simpa
  · exact fun _ _ => hj.base.limit.mono fun _ hz => hx hz.1
  intro ρ hρ
  refine tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have he : 0 < ε/3 := by positivity
  filter_upwards [hd,tendstoUniformlyOn_iff.mp (h.off ρ hρ) _ he,
    (tendstoUniformlyOn_iff (α := Transverse X E) (F := fun i => mixed (F i))
      (f := mixed f)).mp hu _ he] with i hi hx hy z hz
  have hs' := h.smooth z hz.1 (dist_pos.mp (hρ.trans_le hz.2))
  exact (split_dist hs' (hi _ hz.1)).trans_lt (by linarith [hx z hz,hy z hz.1])

end Vacuum.Flow
