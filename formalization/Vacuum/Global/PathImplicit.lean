module

public import Vacuum.Global.PathIntegral

/-!
# The path equation as a smooth inverse problem

At time scale zero the derivative of (s,u) ↦ (s,u−sB(u)) is a
triangular linear equivalence. This proves smoothness jointly in
the scale and the initial data without a differentiated ODE as
an extra hypothesis.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Vacuum.Global.Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : E} {k : ℕ}

theorem scaled_equation {B : E → E} (hB : ContDiffAt ℝ k B x) (hk : k ≠ 0) :
    ∃ u : ℝ × E → E, ContDiffAt ℝ k u (0,x) ∧ u (0,x) = x ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),x), u p = p.2 + p.1 • B (u p) := by
  let p : ℝ × E := (0,x)
  let G (q : ℝ × E) := (q.1,q.2 - q.1 • B q.2)
  let L := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (-((ContinuousLinearMap.id ℝ ℝ).smulRight (B x)))
  have hkn : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hk
  have hBB : ContDiffAt ℝ k (fun q : ℝ × E => B q.2) p :=
    hB.comp p contDiffAt_snd
  have hG : ContDiffAt ℝ k G p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (contDiffAt_fst.smul hBB))
  have hG' : HasFDerivAt G L.toContinuousLinearMap p := by
    have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
    have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
    have h := h₁.prodMk (h₂.sub (h₁.smul (hBB.differentiableAt hkn).hasFDerivAt))
    convert h using 1
    apply ContinuousLinearMap.ext
    intro z
    simp [p,L,sub_eq_add_neg]
  have hp : G p = p := by simp [G,p]
  let H := hG.localInverse hG' hkn
  have hH : ContDiffAt ℝ k H p := by
    simpa only [hp] using hG.to_localInverse hG' hkn
  have h₀ : H p = p := by
    simpa only [hp] using hG.localInverse_apply_image hG' hkn
  have hi : ∀ᶠ q in 𝓝 p, G (H q) = q := by
    have h := (hG.hasStrictFDerivAt hG' hkn).eventually_right_inverse
    rw [hp] at h
    exact h
  refine ⟨fun q => (H q).2,hH.snd,congrArg Prod.snd h₀,?_⟩
  filter_upwards [hi] with q hq
  have h₁ : (H q).1 = q.1 := by exact (show (G (H q)).1 = q.1 from congrArg Prod.fst hq)
  have h₂ : (H q).2 - (H q).1 • B (H q).2 = q.2 := congrArg Prod.snd hq
  rw [h₁] at h₂
  exact sub_eq_iff_eq_add.mp h₂

theorem banach_flow {f : E → E} (hf : ContDiffAt ℝ k f x) (hk : k ≠ 0) :
    ∃ u : ℝ × E → C(Window,E),
      ContDiffAt ℝ k u (0,x) ∧ u (0,x) = ContinuousMap.const Window x ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),x),
        u p (cut 0) = p.2 ∧
        ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt (u p ∘ cut) (p.1 • f (u p (cut t))) t := by
  let A := ContinuousLinearMap.const ℝ (M := E) Window
  let B := integrate E ∘ lift f
  have h₀ : ∀ t, ContDiffAt ℝ k f (A x t) := fun _ => hf
  have hB : ContDiffAt ℝ k B (A x) :=
    (integrate E).contDiff.contDiffAt.comp _ (lift_regular h₀)
  obtain ⟨v,hv,hv₀,hv'⟩ := scaled_equation hB hk
  let T (p : ℝ × E) := (p.1,A p.2)
  let u := v ∘ T
  have hT : ContDiffAt ℝ k T (0,x) :=
    contDiffAt_fst.prodMk (A.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have hu : ContDiffAt ℝ k u (0,x) := hv.comp (f := T) (0,x) hT
  have hinit : u (0,x) = A x := hv₀
  have he : ∀ᶠ p in 𝓝 ((0:ℝ),x), u p = A p.2 + p.1 • B (u p) :=
    hT.continuousAt.tendsto.eventually hv'
  have ht : Tendsto u (𝓝 ((0:ℝ),x)) (𝓝 (A x)) := hinit ▸ hu.continuousAt.tendsto
  refine ⟨u,hu,hinit,?_⟩
  filter_upwards [he,ht.eventually (regular_near h₀)] with p hp hreg
  have hval (t : ℝ) :
      u p (cut t) = p.2 + p.1 • integrate E (lift f (u p)) (cut t) :=
    congrArg (fun w : C(Window,E) => w (cut t)) hp
  refine ⟨by rw [hval,integrate_zero,smul_zero,add_zero],?_⟩
  intro t h
  have hd := integrate_deriv (lift f (u p)) h
  rw [lift_apply (fun s => (hreg s).continuousAt)] at hd
  exact ((hd.const_smul p.1).const_add p.2).congr_of_eventuallyEq (Eventually.of_forall hval)

end Vacuum.Global.Paths
