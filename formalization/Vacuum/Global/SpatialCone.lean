module

public import Vacuum.Global.ConeStrip

/-!
# Radial speed from the spatial metric of a timelike strip

A uniform positive lower bound follows from compactness. On the
cone the radial unit vector is orthogonal to the screen. An
operator-norm Lipschitz estimate along the timelike flow controls
the radial component at positive time, including the axis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
namespace Vacuum.Global.Cone

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Type*} [TopologicalSpace B] {K : Set B} {G : B → Form E}

theorem lower [ProperSpace E] (hK : IsCompact K) (hc : ContinuousOn G K)
    (hp : ∀ q ∈ K, ∀ v : E, v ≠ 0 → 0 < G q v v) :
    ∃ k : ℝ, 0 < k ∧ ∀ q ∈ K, ∀ v, k*‖v‖^2 ≤ G q v v := by
  let S := K ×ˢ sphere (0 : E) 1
  have hs : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hf : ContinuousOn (fun z : B × E => G z.1 z.2 z.2) S :=
    ((hc.comp (s := S) continuousOn_fst fun _ h => h.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hex : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ S, k ≤ G z.1 z.2 z.2 := by
    by_cases hn : S.Nonempty
    · obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hn hf
      have hz' : ‖z.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz.2
      have hv : z.2 ≠ 0 := norm_ne_zero_iff.mp (hz'.trans_ne one_ne_zero)
      exact ⟨_,hp z.1 hz.1 z.2 hv,fun w hw => hm hw⟩
    exact ⟨1,zero_lt_one,fun z hz => (hn ⟨z,hz⟩).elim⟩
  obtain ⟨k,hk,hm⟩ := hex
  refine ⟨k,hk,?_⟩
  intro q hq v
  by_cases hv : v = 0
  · simp [hv]
  have hh := norm_pos_iff.mpr hv
  have hs' : ‖v‖⁻¹ • v ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hh.ne']
  have he : k ≤ G q (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hm (q,_) ⟨hq,hs'⟩
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  field_simp at he
  nlinarith [he]

theorem on_cone {H : Form E} {x : E}
    (hs : ∀ v w, H v w = H w v) (hp : ∀ v, 0 ≤ H v v)
    (hr : ∀ v, H x v = ⟪x,v⟫) (ha : x = 0 → ∀ v, H v v = ‖v‖^2) (v : E) :
    speed x v ^ 2 ≤ H v v := by
  unfold speed
  split_ifs with hz
  · exact (ha (norm_eq_zero.mp hz) _).ge
  have h := hp (‖x‖^2 • v - ⟪x,v⟫ • x)
  simp only [map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,hs v x,hr,real_inner_self_eq_norm_sq] at h
  rw [div_pow,div_le_iff₀ (sq_pos_of_ne_zero hz)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hz)
  nlinarith only [h]

theorem radial {H G : Form E} {x v : E} {k C τ d : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hτ : 0 ≤ τ) (hd : 0 < d) (hv : k*‖v‖^2 ≤ G v v)
    (hr : speed x v ^ 2 ≤ H v v) (h : ‖H-G‖ ≤ C*τ) (hg : G v v ≤ d^2) :
    speed x v ≤ (1+(C/k)*τ)*d := by
  have hL : 0 ≤ C/k*τ := by positivity
  have h' : H v v-G v v ≤ C*τ*‖v‖^2 := by
    apply le_trans (le_abs_self _)
    have he := (H-G).le_opNorm₂ v v
    simp only [sub_apply,Real.norm_eq_abs] at he
    rw [sq,← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))
  have h'' : C*τ*‖v‖^2 ≤ (C/k*τ)*d^2 := by
    calc
      _ = (C/k*τ)*(k*‖v‖^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv.trans hg) hL
  apply le_of_sq_le_sq _ (by positivity)
  have hbig : 1 + C/k*τ ≤ (1+C/k*τ)^2 := by nlinarith
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hbig (sq_nonneg _))
  linarith only [hg,h',h'',hr]

end Vacuum.Global.Cone
