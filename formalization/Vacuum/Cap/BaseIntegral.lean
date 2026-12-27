module

public import Vacuum.Cap.BaseTrace
public import Vacuum.Geometry.WedgeFaces

/-! Uniform passage to the characteristic front on the two physical
charts. Only an upper bound on the inward contribution is used. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison

open Geometry Spin Shell Spherical Calc Round Filter Set MeasureTheory Complex
open scoped Topology

variable {P Q : Face} {a b ε : ℝ} {n : ℕ}

def lowerDomain := faceSet (base 0) (top (1/5)) 0
def lowerMap (s : ℝ) (y : FacePoint) := Wedge.ratio.map (liftFace 0 s y)

theorem lower_domain (a b : ℝ) : faceSet (base a) (top b) 0 = lowerDomain := by
  have hf : base a ∘ (0:Fin 4).succAbove = base 0 ∘ (0:Fin 4).succAbove := by
    funext i
    fin_cases i <;> rfl
  have hg : top b ∘ (0:Fin 4).succAbove = top (1/5) ∘ (0:Fin 4).succAbove := by
    funext i
    fin_cases i <;> rfl
  rw [faceSet,hf,hg]
  rfl

theorem lower_cont (s : ℝ) : Continuous (lowerMap s) := by
  apply Wedge.ratio.map_cont.comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [liftFace,Fin.insertNth] <;> fun_prop

theorem lower_mem (hab : a ≤ b) {y : FacePoint} (hy : y ∈ lowerDomain) :
    lowerMap a y ∈ window a b ∧ lowerMap a y 0 / lowerMap a y 1 = a := by
  rw [← lower_domain a b] at hy
  have ht : a ∈ Icc (base a 0) (top b 0) := ⟨le_rfl,hab⟩
  have hx : lowerMap a y ∈ window a b := strip_face ht hy
  have hv := zero_lt_one.trans_le (window_iff.mp hx).1.1
  refine ⟨hx,(div_eq_iff hv.ne').mpr ?_⟩
  simp [lowerMap,Wedge.map_zero,Wedge.map_one,RatioBand.width,liftFace]

namespace Face

def lower (P : Face) (C : Cutoff) (A : Multiplier) (s : ℝ) :=
  Wedge.ratio.face P.M (localize (P.measured C A)) (base s) (top (1/5)) 0 s

theorem lower_eq (P : Face) (C : Cutoff) (A : Multiplier) (s : ℝ) :
    P.lower C A s = ∫ y in lowerDomain, P.located C A s (lowerMap s y) := by
  rw [lower,optical_face,lower_domain]
  apply setIntegral_congr_fun (show MeasurableSet lowerDomain from measurableSet_Icc)
  intro y _
  simp only [Wedge.ratio,located,angularFlux,localize,map_smul,smul_eq_mul,mul_one,lowerMap]
  ring

theorem lower_regular {C : Cutoff} {A : Multiplier}
    (hr : Wedge.ratio.Regular P.M (P.measured C A) (base a) (top b)) :
    ContinuousOn (P.located C A a) (window a b) := by
  have hf : ContinuousOn (fun x => sloped a (P.measured C A x)) (window a b) :=
    (sloped a).continuous.comp_continuousOn hr.cont
  exact partition_continuous.continuousOn.mul ((P.M.volumeContinuous hr.domain).mul hf)

theorem lower_bound {C : Cutoff} {A : Multiplier} {K : ℝ} (ha : a ≤ 1/5)
    (hr : Wedge.ratio.Regular P.M (P.measured C A) (base a) (top (1/5)))
    (hh : ∀ x ∈ window a (1/5), x 0/x 1 = a → P.located C A a x ≤ K) :
    P.lower C A a ≤ volume.real lowerDomain * K := by
  rw [P.lower_eq,← smul_eq_mul,← setIntegral_const]
  have hm : MapsTo (lowerMap a) lowerDomain (window a (1/5)) :=
    fun _ hy => (lower_mem ha hy).1
  have hi := ((lower_regular hr).comp (lower_cont a).continuousOn hm).integrableOn_compact
    (μ:=volume) isCompact_Icc
  apply setIntegral_mono_on hi (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc
  exact fun y hy => hh _ (lower_mem ha hy).1 (lower_mem ha hy).2

end Face

theorem lower_small (hp : P.Positive n ε) (hq : Q.Positive n ε)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Windows P Q s (1/5) →
      ∀ C A, P.lower C A s + Q.lower C A s ≤ r := by
  obtain ⟨K,hk,hK⟩ := bounded_charts
  have ht : 0 ≤ 2 * volume.real lowerDomain * K :=
    mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (zero_le_one.trans hk)
  let d := r / (1 + 2*volume.real lowerDomain*K)
  have hd : 0 < d := div_pos hr (by linarith only [ht])
  have he : d * (1 + 2*volume.real lowerDomain*K) = r :=
    div_mul_cancel₀ _ (by linarith only [ht])
  filter_upwards [hp.small_flux hd,hq.small_flux hd] with s h₁ h₂
  intro hw C A
  have hh (x : Vec) (hx : x ∈ window s (1/5)) (hs : x 0/x 1 = s) :=
    hw.localized hk hK hd.le le_rfl C A hs hx
      (fun y hy ht => h₁ y hy ht C A) (fun y hy ht => h₂ y hy ht C A)
  have hn := Face.lower_bound hw.ordered (hw.north C A)
    (fun x hx hs => (hh x hx hs).1)
  have hu := Face.lower_bound hw.ordered (hw.south C A)
    (fun x hx hs => (hh x hx hs).2)
  linarith only [he,hd,hn,hu]

end Vacuum.Cap.Comparison
