module

public import Vacuum.Cap.IncomingAverage

/-! Recovery of the transverse component. Its singular multiplier
requires the index-three curvature weight and the sharper unweighted
connection estimates for the regular coefficients. -/

@[expose] public section
noncomputable section

namespace Vacuum.Cap.Comparison.Face

open Geometry Spin Shell Complex Spherical Calc Round
open scoped ComplexConjugate

structure BoundedPair (P : Face) (x : Vec) (ε : ℝ) (a b : ℂ) : Prop where
  left : normSq a ≤ ε^2
  right : normSq b ≤ ε^2
  delta : normSq (a-b) ≤ P.difference x

variable {P : Face} {n : ℕ} {x : Vec} {ε : ℝ} {a b c d : ℂ}

theorem BoundedPair.conjugate (h : P.BoundedPair x ε a b) :
    P.BoundedPair x ε (conj a) (conj b) := by
  constructor <;> simp only [← map_sub (starRingEnd ℂ),normSq_conj,h.left,h.right,h.delta]

theorem BoundedPair.product (h : P.BoundedPair x ε a b) (k : P.BoundedPair x ε c d)
    (hx : Annular x) :
    singular (x 0/x 1)*normSq (a*c-b*d) ≤ 4*P.exposure ε x := by
  have he : normSq (a*c-b*d) ≤ 4*(ε^2*P.difference x) := by
    apply (product_delta _ _ _ _).trans
    linarith only [mul_le_mul h.delta k.left (normSq_nonneg _) (P.difference_nonneg _),
      mul_le_mul h.right k.delta (normSq_nonneg _) (sq_nonneg _)]
  have hw : singular (x 0/x 1) ≤ envelope (x 0/x 1) := by
    rw [← weak_envelope hx.band]
    exact le_mul_of_one_le_right (zero_le_one.trans hx.band.strong) (weak_large hx.band)
  have hm := mul_le_mul hw he (normSq_nonneg _) (Shell.envelope_nonneg _)
  linarith only [hm,P.exposure_metric ε x]

theorem Sample.bounded_pair (h : P.Sample n x ε) (j : Entry) (hj : j.exponent = 0) :
    P.BoundedPair x ε (connectionField P.M P.E j x) (connectionField P.N P.F j x) := by
  have hv {M : Lorentz} {E : Tetrad} (ht : SmallFields M E n x ε) :
      normSq (connectionField M E j x) ≤ ε^2 := by
    rw [normSq_eq_norm_sq]
    have hm := ht.small.component j
    rw [hj,neg_zero,mag_zero,mul_one] at hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  refine ⟨hv h.left,hv h.right,?_⟩
  rw [gap_entry]
  have hd := gap_entry_bound P.M P.N P.E P.F h.region j
  rw [hj,zero_add,neg_zero,mag_zero,mul_one] at hd
  exact hd.trans (le_add_of_nonneg_right (frameGapSum_nonneg ..))

theorem Sample.transverse_rate (h : P.Sample n x ε) :
    singular (x 0/x 1) * normSq (normal (P.entry .CL) x) ≤
      36*P.exposure ε x + 16*(singular (x 0/x 1)*normSq (P.boost x)) := by
  let H := connectionField P.M P.E .BL x
  let K := connectionField P.N P.F .BL x
  let a := connectionField P.M P.E .Cm x
  let b := connectionField P.N P.F .Cm x
  let c := connectionField P.M P.E .Cbar x
  let d := connectionField P.N P.F .Cbar x
  have hw : singular (x 0/x 1)*normSq (P.wave 3 x) ≤ P.exposure ε x :=
    (density_high (x 0/x 1) (W P.M P.E x-W P.N P.F x) (j:=3) (by decide)).trans
      (P.exposure_curvature ε x)
  have hk : P.BoundedPair x ε H K := h.bounded_pair .BL rfl
  have ha : P.BoundedPair x ε a b := h.bounded_pair .Cm rfl
  have hc : P.BoundedPair x ε c d := h.bounded_pair .Cbar rfl
  have he : normal (P.entry .CL) x = P.wave 3 x + rho x*conj (P.boost x) -
      (a*conj H-b*conj K) - (c*H-d*K) := by
    have hd : normal (P.entry .CL) x =
        D (P.E 0 x) (connectionField P.M P.E .CL) x -
        D (P.F 0 x) (connectionField P.N P.F .CL) x := by
      rw [h.here.N_left,h.here.N_right]
      exact D_sub _ (h.left.diff .CL) (h.right.diff .CL)
    rw [hd,transverse_derivative h.here.left h.here.vacuum_left,
      transverse_derivative h.here.right h.here.vacuum_right]
    simp only [a,b,c,d,H,K,boost,Pi.sub_apply,boost_entry h.here.left,boost_entry h.here.right,
      map_sub,map_neg,wave]
    ring
  have ht (y z p q : ℂ) : normSq (y+z-p-q) ≤ 4*(normSq y+normSq z+normSq p+normSq q) := by
    simpa only [sub_eq_add_neg,neg_neg,normSq_neg] using norm_four y (-z) (-p) q
  have hs := zero_le_one.trans h.region.band.strong
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (radius_bounds h.region).1 (normSq_nonneg (P.boost x))) hs
  rw [he]
  apply (mul_le_mul_of_nonneg_left (ht _ _ _ _) hs).trans
  rw [normSq_mul,normSq_conj]
  linarith only [hu,hw,ha.product hk.conjugate h.region,hc.product hk h.region]

end Vacuum.Cap.Comparison.Face
