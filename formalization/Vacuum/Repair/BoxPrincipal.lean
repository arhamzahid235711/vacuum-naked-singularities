module

public import Vacuum.Repair.RicciReduction

/-!
# Recover the full characteristic scalar wave operator in physical coordinates
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave Hyper
namespace Einstein
open Vacuum.Geometry

variable {z : Event} {T R : ℝ} {p : Space} {F : Spacetime}

lemma split4 (f : Four → ℝ) : ∑ i, f i = f 0 + ∑ i : Index, f i.succ :=
  Fin.sum_univ_succ _

lemma PP_pack (hz : z ∈ cyl T p R) (hf : Regular T p R F) (a b : Four) :
    P a (P b (F ∘ pack.symm)) (pack z) = del (slit a) (del (slit b) F) z := by
  have he : P b (F ∘ pack.symm) =ᶠ[𝓝 (pack z)] del (slit b) F ∘ pack.symm := by
    filter_upwards [(cylinder_open ..).mem_nhds (pack_mem.mpr hz)] with y hy
    obtain ⟨w,rfl⟩ := pack.surjective y
    rw [Function.comp_apply,pack.symm_apply_apply,P_pack _ (hf _ (pack_mem.mp hy))]
  rw [P_congr a he,P_pack _ (del_smooth (hf z hz) _)]

lemma box_split {q : Quads} (hq : Good q) (hz : z ∈ cyl T p R) (hf : Regular T p R F) :
    box4 q (F ∘ pack.symm) (pack z) =
      upper 0 0 q * td (td F) z +
      (∑ k : Index, 2 * upper 0 k.succ q * sd k (td F) z) +
      (∑ k : Index, ∑ j : Index, upper k.succ j.succ q * sd k (sd j F) z) := by
  have ht : del none F =ᶠ[𝓝 z] td F :=
    ((cyl_open ..).eventually_mem hz).mono fun _ hy => del_time (hf _ hy)
  have hs (k) : del (some k) F =ᶠ[𝓝 z] sd k F :=
    ((cyl_open ..).eventually_mem hz).mono fun _ hy => del_space (hf _ hy) k
  simp only [box4,split4,PP_pack hz hf,slit_zero,slit_succ,Finset.sum_add_distrib]
  have he (k : Index) : del none (del (some k) F) z = sd k (td F) z := by
    rw [del_comm (hf _ hz),del_congr _ ht,del_space (hf.time z hz)]
  simp only [he,fun k => del_congr k ht,fun k j => del_congr k (hs j),
    del_time (hf.time z hz),del_space (hf.time z hz),
    fun j => del_space (hf.space j z hz),fun i : Index => upper_symm hq.signature i.succ 0]
  simp only [two_mul,add_mul,Finset.sum_add_distrib]
  ring

theorem box_wave {q : Quads} (hq : Good q) (hz : z ∈ cyl T p R) (hf : Regular T p R F) :
    box4 q (F ∘ pack.symm) (pack z) =
      upper 0 0 q * wave (harmonic.B q) (harmonic.C q) F z := by
  have hn := hq.timelike.ne
  rw [box_split hq hz hf,wave,mul_sub,mul_sub,sub_eq_add_neg,sub_eq_add_neg]
  simp only [drift,spatial,harmonic,Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp

theorem box_packed {q : Quads} {f : Scalar4} (hq : Good q) (hz : z ∈ cyl T p R)
    (hf : Regular T p R (f ∘ pack)) :
    box4 q f (pack z) = upper 0 0 q * wave (harmonic.B q) (harmonic.C q) (f ∘ pack) z := by
  simpa only [Function.comp_assoc,ContinuousLinearEquiv.self_comp_symm,Function.comp_id]
    using box_wave hq hz hf

end Einstein
end Vacuum.Repair
