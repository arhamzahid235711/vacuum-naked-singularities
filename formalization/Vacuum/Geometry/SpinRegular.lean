module

public import Vacuum.Geometry.VacuumBulk
import Mathlib.Tactic.FinCases

/-!
Precise finite regularity of the actual measured fields. The smoothness
order of the curvature slots uses two metric derivatives. The correction
uses one derivative each of the metric and frame.
-/
@[expose] public section
noncomputable section

namespace Vacuum.Geometry

open Complex

variable {x : Vec} {M : Lorentz} {n : WithTop ℕ∞}

theorem Lorentz.R_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1+1) M.g x)
    {a b c : Vec → Vec} (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hc : ContDiffAt ℝ n c x) :
    ContDiffAt ℝ n (fun y => M.R y (a y) (b y) (c y)) x := by
  have hc₁ := M.Γ_regular hx hg
  have hc₀ : ContDiffAt ℝ n M.Γ x := hc₁.of_le le_self_add
  have hd := hc₁.fderiv_right (m:=n) le_rfl
  exact (((((hd.clm_apply ha).clm_apply hb).clm_apply hc).sub
    (((hd.clm_apply hb).clm_apply ha).clm_apply hc)).add
    ((hc₀.clm_apply ha).clm_apply ((hc₀.clm_apply hb).clm_apply hc))).sub
    ((hc₀.clm_apply hb).clm_apply ((hc₀.clm_apply ha).clm_apply hc))

namespace Spin

variable {E : Tetrad}

theorem mk_regular {f g : Vec → ℝ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => (⟨f y,g y⟩:ℂ)) x :=
  equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

theorem components_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ n (E i) x) (i j k l : Slot) :
    ContDiffAt ℝ n (fun y => components M E y i j k l) x :=
  ((hg.of_le (le_self_add.trans le_self_add)).clm_apply
    (Lorentz.R_regular hx hg (he i) (he j) (he l))).clm_apply (he k)

theorem W_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ n (E i) x) (i : Fin 5) :
    ContDiffAt ℝ n (fun y => W M E y i) x := by
  have hd := components_regular hx hg he
  fin_cases i <;> simp [W,read,blade] <;> apply mk_regular
  all_goals first | apply hd | apply ContDiffAt.div_const; apply hd |
    apply ContDiffAt.div_const; exact (hd _ _ _ _).neg | exact (hd _ _ _ _).neg

theorem rot_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) (i j k : Slot) :
    ContDiffAt ℝ n (rot M E i j k) x := by
  have hu (l : Slot) : ContDiffAt ℝ n (E l) x := (he l).of_le le_self_add
  have hd : ContDiffAt ℝ n (fderiv ℝ (E j)) x := (he j).fderiv_right le_rfl
  have hh := ((M.Γ_regular hx hg).clm_apply (hu i)).clm_apply (hu j)
  have hv : ContDiffAt ℝ n (fun y => M.cov id (E i y) (E j) y) x := by
    simp only [Lorentz.cov,D_id,id_eq]
    exact (hd.clm_apply (hu i)).add hh
  exact ((hg.of_le le_self_add).clm_apply hv).clm_apply (hu k)

theorem Bm_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) : ContDiffAt ℝ n (Bm M E) x := by
  have h := rot_regular hx hg he
  exact mk_regular (((h 2 0 2).sub (h 3 0 3)).div_const 2)
    (((h 2 0 3).add (h 3 0 2)).div_const 2)

theorem Cbar_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) : ContDiffAt ℝ n (Cbar M E) x := by
  have h := rot_regular hx hg he
  exact mk_regular (((h 2 1 2).sub (h 3 1 3)).div_const 2)
    (((h 2 1 3).add (h 3 1 2)).neg.div_const 2)

theorem correction_regular (hx : x ∈ M.domain) (hg : ContDiffAt ℝ (n+1) M.g x)
    (he : ∀ i, ContDiffAt ℝ (n+1) (E i) x) : ContDiffAt ℝ n (correction M E) x :=
  (Cbar_regular hx hg he).mul (Bm_regular hx hg he)

theorem square_regular {f : Vec → ℂ} (hf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun y => normSq (f y)) x := by
  have hr := reCLM.contDiff.contDiffAt.comp x hf
  have hi := imCLM.contDiff.contDiffAt.comp x hf
  simp only [normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem pair_regular {f g : Vec → ℂ} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (he : ∀ i, ContDiffAt ℝ n (E i) x) :
    ContDiffAt ℝ n (pairCurrent E f g) x := by
  have hc := (conjCLE.contDiff.contDiffAt.comp x hf).mul hg
  have hr := reCLM.contDiff.contDiffAt.comp x hc
  have hi := imCLM.contDiff.contDiffAt.comp x hc
  have hs : ContDiffAt ℝ n (fun y => side₁ (f y) (g y)) x := contDiffAt_const.mul hr
  have ht : ContDiffAt ℝ n (fun y => side₂ (f y) (g y)) x := contDiffAt_const.mul hi
  exact ((((square_regular hf).fun_smul (he 1)).add
    ((square_regular hg).fun_smul (he 0))).add (hs.fun_smul (he 2))).add
    (ht.fun_smul (he 3))

end Spin
end Vacuum.Geometry
