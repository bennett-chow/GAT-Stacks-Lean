/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inverse estimates and coverage for the actual chart transition

The map is a supplied C¹ partial diffeomorphism `T`, and `A` is the SAME
fixed linear isometry used in its derivative and anchored affine estimates.
If their error is at most `η < 1`, the actual inverse has derivative and
anchored affine error at most `η / (1 - η)`, relative to `A.symm`. The inverse
anchor and membership in the actual source and target are retained.

The separate coverage theorem assumes a whole closed source ball and the
derivative bound there. It derives the pairwise affine estimate by the convex
mean value theorem, and reuses `ApproximatesLinearOn` surjectivity to cover
the whole open ball of radius `(1 - η) * R`. It does not assume coverage.
The coordinate space is complete only for this coverage argument. It need
not have positive dimension; the auxiliary right inverse has bound one even
on the zero space. No completeness of a Riemannian source is introduced.

For the intended reverse symmetry comparison, the forward anchor is
`T a = b` (usually `b = 0`); the reverse source center is `b` and its target
center is `a`. No new isometry, weak witness or chart is selected here.
-/

noncomputable section
open Manifold Set Filter Metric
open scoped Manifold ContDiff Topology

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inverse_transition_fderiv_right_inverse
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    {w : E} (hw : w ∈ T.target) (v : E) :
    fderiv ℝ T (T.symm w) (fderiv ℝ T.symm w v) = v := by
  have heq : (T ∘ T.symm) =ᶠ[𝓝 w] (id : E → E) := by
    filter_upwards [T.open_target.mem_nhds hw] with y hy
    exact T.apply_symm_apply hy
  have hT : DifferentiableAt ℝ T (T.symm w) :=
    (T.mdifferentiableAt (by simp) (T.map_target hw)).differentiableAt
  have hS : DifferentiableAt ℝ T.symm w :=
    (T.symm.mdifferentiableAt (by simp) hw).differentiableAt
  have hcomp := fderiv_comp w hT hS
  have hsame : fderiv ℝ (T ∘ T.symm) w = ContinuousLinearMap.id ℝ E := by
    simpa only [fderiv_id] using heq.fderiv_eq (𝕜 := ℝ)
  exact congrArg (fun L : E →L[ℝ] E => L v) (hcomp.symm.trans hsame)

private theorem inverse_transition_derivative_error
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : E ≃ₗᵢ[ℝ] E) {w : E} (hw : w ∈ T.target) {η : ℝ}
    (hη : η < 1)
    (hD : ‖fderiv ℝ T (T.symm w) -
      A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η) :
    ‖fderiv ℝ T.symm w -
      A.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η / (1 - η) := by
  let D := fderiv ℝ T (T.symm w)
  let B := fderiv ℝ T.symm w
  let Ac : E →L[ℝ] E := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hη₀ : 0 ≤ η := (norm_nonneg (D - Ac)).trans hD
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hright (v : E) : D (B v) = v :=
    inverse_transition_fderiv_right_inverse T hw v
  have herr (v : E) : ‖(D - Ac) v‖ ≤ η * ‖v‖ :=
    ((D - Ac).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
  have hB (v : E) : ‖B v‖ ≤ (1 - η)⁻¹ * ‖v‖ := by
    apply (le_inv_mul_iff₀ hpos).mpr
    have ht : ‖B v‖ ≤ ‖v‖ + ‖(D - Ac) (B v)‖ := by
      calc
        ‖B v‖ = ‖A (B v)‖ := (A.norm_map _).symm
        _ = ‖v - (D - Ac) (B v)‖ := by
          change ‖A (B v)‖ = ‖v - (D (B v) - A (B v))‖
          rw [hright, sub_sub_cancel]
        _ ≤ ‖v‖ + ‖(D - Ac) (B v)‖ := norm_sub_le _ _
    nlinarith only [ht, herr (B v)]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hη₀ hpos.le)
  intro v
  change ‖B v - A.symm v‖ ≤ η / (1 - η) * ‖v‖
  calc
    ‖B v - A.symm v‖ = ‖A (B v - A.symm v)‖ := (A.norm_map _).symm
    _ = ‖A (B v) - v‖ := by rw [map_sub, A.apply_symm_apply]
    _ = ‖(D - Ac) (B v)‖ := by
      change ‖A (B v) - v‖ = ‖D (B v) - A (B v)‖
      rw [hright, norm_sub_rev]
    _ ≤ η * ‖B v‖ := herr (B v)
    _ ≤ η * ((1 - η)⁻¹ * ‖v‖) := mul_le_mul_of_nonneg_left (hB v) hη₀
    _ = η / (1 - η) * ‖v‖ := by rw [div_eq_mul_inv, mul_assoc]

private theorem inverse_transition_affine_error
    (A : E ≃ₗᵢ[ℝ] E) (s t : E) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1)
    (herror : ‖t - A s‖ ≤ η * ‖s‖) :
    ‖s - A.symm t‖ ≤ η / (1 - η) * ‖t‖ := by
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hlower : (1 - η) * ‖s‖ ≤ ‖t‖ := by
    have ht : ‖s‖ ≤ ‖t‖ + ‖t - A s‖ := by
      calc
        ‖s‖ = ‖A s‖ := (A.norm_map _).symm
        _ = ‖t - (t - A s)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖t‖ + ‖t - A s‖ := norm_sub_le _ _
    nlinarith only [ht, herror]
  have hs : ‖s‖ ≤ (1 - η)⁻¹ * ‖t‖ := (le_inv_mul_iff₀ hpos).mpr hlower
  calc
    ‖s - A.symm t‖ = ‖A (s - A.symm t)‖ := (A.norm_map _).symm
    _ = ‖t - A s‖ := by rw [map_sub, A.apply_symm_apply, norm_sub_rev]
    _ ≤ η * ‖s‖ := herror
    _ ≤ η * ((1 - η)⁻¹ * ‖t‖) := mul_le_mul_of_nonneg_left hs hη₀
    _ = η / (1 - η) * ‖t‖ := by rw [div_eq_mul_inv, mul_assoc]

/-- The actual inverse retains the anchor and the same inverse isometry.
Both error estimates hold on the actual image of the supplied source set. -/
theorem inverse_bounds_on_image
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : E ≃ₗᵢ[ℝ] E) {s : Set E} {a b : E} {η : ℝ}
    (hsource : s ⊆ T.source) (ha : a ∈ s) (hanchor : T a = b)
    (hη₀ : 0 ≤ η) (hη : η < 1)
    (hD : ∀ z ∈ s, ‖fderiv ℝ T z -
      A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (haffine : ∀ z ∈ s, ‖T z - b - A (z - a)‖ ≤ η * ‖z - a‖) :
    b ∈ T.target ∧ T.symm b = a ∧
      ∀ w ∈ T '' s, w ∈ T.target ∧ T.symm w ∈ s ∧
        ‖fderiv ℝ T.symm w -
          A.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η / (1 - η) ∧
        ‖T.symm w - a - A.symm (w - b)‖ ≤ η / (1 - η) * ‖w - b‖ := by
  have hb : b ∈ T.target := hanchor ▸ T.map_source (hsource ha)
  have hback : T.symm b = a := by
    rw [← hanchor]
    exact T.symm_apply_apply (hsource ha)
  refine ⟨hb, hback, ?_⟩
  rintro w ⟨z, hz, rfl⟩
  have hzt : T z ∈ T.target := T.map_source (hsource hz)
  have hzinv : T.symm (T z) = z := T.symm_apply_apply (hsource hz)
  refine ⟨hzt, hzinv.symm ▸ hz, ?_, ?_⟩
  · apply inverse_transition_derivative_error T A hzt hη
    rw [hzinv]
    exact hD z hz
  · rw [hzinv]
    exact inverse_transition_affine_error A (z - a) (T z - b) hη₀ hη (haffine z hz)

/-- A controlled derivative on the whole closed source ball yields coverage
of the entire smaller open target ball by the original open source ball.
Completeness concerns only the coordinate space used by the contraction argument. -/
theorem ball_subset_image_ball_of_fderiv_sub_isometry_le [CompleteSpace E]
    (T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E 1)
    (A : E ≃ₗᵢ[ℝ] E) {a b : E} {η R : ℝ}
    (hR : 0 ≤ R) (hη₀ : 0 ≤ η) (hη : η < 1)
    (hsource : closedBall a R ⊆ T.source) (hanchor : T a = b)
    (hD : ∀ z ∈ closedBall a R, ‖fderiv ℝ T z -
      A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η) :
    ball b ((1 - η) * R) ⊆ T '' ball a R := by
  let Ac : E →L[ℝ] E := A.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff (z : E) (hz : z ∈ closedBall a R) : DifferentiableAt ℝ T z :=
    (T.mdifferentiableAt (by simp) (hsource hz)).differentiableAt
  have happ : ApproximatesLinearOn T Ac (closedBall a R) ⟨η, hη₀⟩ := by
    intro x hx y hy
    exact (convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le'
      hdiff hD hy hx
  -- Using the valid bound one avoids a nonzero-dimension hypothesis for the
  -- operator norm of the inverse isometry.
  let Aright : Ac.NonlinearRightInverse :=
    { toFun := A.symm
      nnnorm := 1
      bound' := by intro v; simp only [A.symm.norm_map, NNReal.coe_one, one_mul, le_refl]
      right_inv' := A.apply_symm_apply }
  have hsurj : SurjOn T (closedBall a R) (closedBall b ((1 - η) * R)) := by
    have h := happ.surjOn_closedBall_of_nonlinearRightInverse Aright hR Subset.rfl
    change SurjOn T (closedBall a R)
      (closedBall (T a) (((1 : ℝ)⁻¹ - η) * R)) at h
    simpa only [inv_one, hanchor] using h
  intro w hw
  obtain ⟨z, hz, hzw⟩ := hsurj (ball_subset_closedBall hw)
  have he := happ z hz a (mem_closedBall_self hR)
  change ‖T z - T a - A (z - a)‖ ≤ η * ‖z - a‖ at he
  rw [hanchor, hzw] at he
  have hlower : (1 - η) * ‖z - a‖ ≤ ‖w - b‖ := by
    have ht : ‖z - a‖ ≤ ‖w - b‖ + ‖w - b - A (z - a)‖ := by
      calc
        ‖z - a‖ = ‖A (z - a)‖ := (A.norm_map _).symm
        _ = ‖(w - b) - (w - b - A (z - a))‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w - b‖ + ‖w - b - A (z - a)‖ := norm_sub_le _ _
    nlinarith only [ht, he]
  have hsmall : ‖w - b‖ < (1 - η) * R := by
    simpa only [mem_ball, dist_eq_norm] using hw
  have hzopen : ‖z - a‖ < R :=
    (mul_lt_mul_iff_right₀ (sub_pos.mpr hη)).mp (hlower.trans_lt hsmall)
  exact ⟨z, by simpa only [mem_ball, dist_eq_norm] using hzopen, hzw⟩

end PartialDiffeomorph
end
