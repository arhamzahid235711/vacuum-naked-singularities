module

public import Vacuum.Repair.DataMap

/-!
# Canonical smooth compact initialization of the full reduced state
-/
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Vacuum.Repair

open Wave
namespace Hyper

abbrev Pairs (ι : Type*) := Bool × ι

variable {ι : Type*} [Fintype ι] {Q : Model ι}

def initialPart (u : State (Layer (Pairs ι))) : State ι := fun i => u (none,false,i)

def encode (Q : Model ι) (a : Node ι) (u : State (Layer (Pairs ι))) : ℝ :=
  match a.2 with
  | none => u (none,false,a.1)
  | some none => u (none,true,a.1)
  | some (some d) => Q.scale d (initialPart u) *
    ∑ k, vector d k * u (some k,false,a.1)

def prepare (Q : Model ι) (D : Wave.Field (Pairs ι)) := applyState (encode Q) (spatialLayer D)

lemma initialPart_smooth : ContDiff ℝ ∞ (initialPart (ι:=ι)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ => ℝ) (none,false,i)

omit [Fintype ι] in
lemma encode_zero (Q : Model ι) (a : Node ι) : encode Q a 0 = 0 := by
  rcases a with ⟨i,_|(_|d)⟩ <;> simp [encode]

lemma Background.encode (h : Background Q) : SmoothMap (Hyper.encode Q) := by
  refine ⟨encode_zero Q,?_⟩
  have hp : Tendsto initialPart (𝓝 (0 : State (Layer (Pairs ι)))) (𝓝 (0 : State ι)) :=
    initialPart_smooth.continuous.continuousAt
  filter_upwards [hp.eventually h.base,hp.eventually h.admissible] with u hu ha
  rintro ⟨i,_|(_|d)⟩
  · exact (contDiff_apply ℝ (fun _ => ℝ) (none,false,i)).contDiffAt
  · exact (contDiff_apply ℝ (fun _ => ℝ) (none,true,i)).contDiffAt
  have hs := (multiplier_regular hu.2.2 ha d).comp (f:=initialPart) u initialPart_smooth.contDiffAt
  exact hs.mul (ContDiffAt.sum (s:=Finset.univ) fun k _ => contDiffAt_const.mul
    (contDiff_apply ℝ (fun _ => ℝ) (some k,false,i)).contDiffAt)

lemma Background.control (h : Background Q) (m : ℕ) :
    ∃ r C, MapControl (m+1) m r C (prepare Q) := by
  obtain ⟨r,C,hc⟩ := h.encode.control m
  exact ⟨_,_,(spatial_layer_control m one_pos).comp hc⟩

variable {D : Wave.Field (Pairs ι)} {Y : Column (Node ι)}

omit [Fintype ι] in
lemma initial_compatible (h : ∀ a, atTime (Y a) 0 = prepare Q D a) (x : Space) :
    Compatible Q Y (0,x) := by
  have hu (i : ι) : atTime (field Y i) 0 = D (false,i) := h (i,fieldSlot)
  have he : evaluate (field Y) (0,x) = initialPart (atPoint (spatialLayer D) x) :=
    funext fun i => congrFun (hu i) x
  intro d i
  have hr : rays d Y i (0,x) = prepare Q D (i,beamSlot d) x := congrFun (h _) x
  rw [hr,he,along]
  have hk (k) : sd k (field Y i) (0,x) = diff k (D (false,i)) x := by
    change diff k (atTime (field Y i) 0) x = _
    rw [hu]
  simp_rw [hk]
  rfl

end Hyper
end Vacuum.Repair
