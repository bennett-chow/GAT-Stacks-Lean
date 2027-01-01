/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.ClosedBallSimilarity
import RicciFlow.CheegerNaber2015.Stratification.ConeBallMaps

/-! Transport of the two based approximate charts and their off-axis test under similarities. -/

noncomputable section

open Set WithLp

namespace Metric

variable {X A Y B : Type*} [MetricSpace X] [MetricSpace A] [MetricSpace Y] [MetricSpace B]
  {c r s : ℝ}

/-- The restricted equivalence with both marked points specified explicitly. -/
def closedBallSimilarityAt (e : X ≃ A) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {p : X} {p' : A}
    (hp : e p = p') (hs : s = c * r) : closedBall p r ≃ closedBall p' s :=
  (closedBallSimilarityEquiv e hc he p hs).trans (Set.equivOfEq (by rw [hp]))

theorem closedBallSimilarityAt_apply (e : X ≃ A) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {p : X} {p' : A}
    (hp : e p = p') (hs : s = c * r) (x : closedBall p r) :
    (closedBallSimilarityAt e hc he hp hs x).val = e x := rfl

theorem closedBallSimilarityAt_symm_apply (e : X ≃ A) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y) {p : X} {p' : A}
    (hp : e p = p') (hs : s = c * r) (x : closedBall p' s) :
    ((closedBallSimilarityAt e hc he hp hs).symm x).val = e.symm x := rfl

/-- Conjugate a based GH approximation along two similarities with the same factor. -/
theorem IsBasedBallApproximation.scale {p : X} {p' : A} {q : Y} {q' : B}
    {ε : ℝ} {f : closedBall p r → closedBall q r} (hr : 0 ≤ r)
    (H : IsBasedBallApproximation hr f ε) (e : X ≃ A) (j : Y ≃ B) (hc : 0 < c)
    (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hj : ∀ x y, dist (j x) (j y) = c * dist x y) (hp : e p = p') (hq : j q = q')
    (hs : s = c * r) :
    IsBasedBallApproximation (hs ▸ mul_nonneg hc.le hr)
      (closedBallSimilarityAt j hc hj hq hs ∘ f ∘ (closedBallSimilarityAt e hc he hp hs).symm)
      (c * ε) := by
  let U := closedBallSimilarityAt e hc he hp hs
  let V := closedBallSimilarityAt j hc hj hq hs
  have hU (x y : closedBall p r) : dist (U x) (U y) = c * dist x y := he _ _
  have hV (x y : closedBall q r) : dist (V x) (V y) = c * dist x y := hj _ _
  constructor
  · let x₀ : closedBall p r := ⟨p, mem_closedBall_self hr⟩
    have hx : U x₀ = ⟨p', mem_closedBall_self (hs ▸ mul_nonneg hc.le hr)⟩ := Subtype.ext hp
    change dist (j (f (U.symm _))) q' ≤ _
    rw [← hx, U.symm_apply_apply, ← hq, hj]
    exact mul_le_mul_of_nonneg_left H.center hc.le
  · intro x y
    change |dist (V (f (U.symm x))) (V (f (U.symm y))) - dist x y| ≤ _
    have hu := hU (U.symm x) (U.symm y)
    rw [U.apply_symm_apply, U.apply_symm_apply] at hu
    rw [hV, hu, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (H.distortion _ _) hc.le
  · intro y
    obtain ⟨z, hz⟩ := H.dense (V.symm y)
    refine ⟨U z, ?_⟩
    change dist (V (f (U.symm (U z)))) y ≤ _
    rw [U.symm_apply_apply]
    calc
      dist (V (f z)) y = dist (V (f z)) (V (V.symm y)) := by rw [V.apply_symm_apply]
      _ = c * dist (f z) (V.symm y) := hV _ _
      _ ≤ c * ε := mul_le_mul_of_nonneg_left hz hc.le

namespace SplitCone

variable {k : ℕ} {Z : Type*} [MetricSpace Z]

/-- The underlying bijection of the cone dilation about the original axis origin. -/
def dilationEquiv (k : ℕ) (Z : Type*) [MetricSpace Z] (c : ℝ) (hc : 0 < c) :
    SplitCone k Z ≃ SplitCone k Z := Equiv.ofBijective (dilate c hc)
  ⟨fun x y hxy => dist_eq_zero.mp (by
    have he := dist_dilate c hc x y
    rw [hxy, dist_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc.ne'), surjective_dilate c hc⟩

theorem dilationEquiv_axis (c : ℝ) (hc : 0 < c) (a : EuclideanSpace ℝ (Fin k)) :
    dilationEquiv k Z c hc (axis a) = axis (c • a) := rfl

theorem dilationEquiv_symm_axis (c : ℝ) (hc : 0 < c) (a : EuclideanSpace ℝ (Fin k)) :
    (dilationEquiv k Z c hc).symm (axis a) = axis (c⁻¹ • a) := by
  apply (dilationEquiv k Z c hc).injective
  rw [Equiv.apply_symm_apply, dilationEquiv_axis, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end SplitCone
end Metric
