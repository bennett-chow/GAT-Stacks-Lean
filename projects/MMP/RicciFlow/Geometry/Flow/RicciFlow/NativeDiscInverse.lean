/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEllipticity

/-! # Quantitative analytic inverse on a projected chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- A single branch with the specified open source, a closed
target ball, analytic inverse on the whole image and the
actual inverse differential at the center. -/
def nativeDiscInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → E) (x : E) (D : E ≃L[ℂ] E) (r R : ℝ) (B : OpenPartialHomeomorph E E) : Prop :=
  (B : E → E) = f ∧ B.source = ball x r ∧ closedBall (f x) R ⊆ B.target ∧
  B.symm (f x) = x ∧ AnalyticOnNhd ℂ B.symm B.target ∧
  HasFDerivAt B.symm (D.symm : E →L[ℂ] E) (f x)

/-- The inverse norm need only be bounded above by N. -/
def nativeDiscInverseContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    (f : E → E) (x : E) (D : E ≃L[ℂ] E) (N r R : ℝ),
    0 < N → 0 < r → 0 < R → 4 * N * R ≤ r →
    HasFDerivAt f (D : E →L[ℂ] E) x → ‖(D.symm : E →L[ℂ] E)‖ ≤ N →
    AnalyticOnNhd ℂ f (ball x r) →
    (∀ z ∈ ball x r, ‖fderiv ℂ f z - (D : E →L[ℂ] E)‖ ≤ 1 / (2 * N)) →
    ∃ B, nativeDiscInverse f x D r R B

private theorem linear_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (D : E ≃L[ℂ] E) (G : E →L[ℂ] E) (c : ℝ≥0)
    (hc : c < ‖(D.symm : E →L[ℂ] E)‖₊⁻¹) (hg : ‖G - (D : E →L[ℂ] E)‖ ≤ c) :
    ∃ L : E ≃L[ℂ] E, G = (L : E →L[ℂ] E) := by
  have ha : ApproximatesLinearOn G (D : E →L[ℂ] E) univ c := by
    intro x _ y _
    rw [← map_sub]
    exact (G - (D : E →L[ℂ] E)).le_of_opNorm_le hg _
  have hi := injOn_univ.mp (ha.injOn (Or.inr hc))
  have hs := ha.surjective (Or.inr hc)
  exact ⟨ContinuousLinearEquiv.ofBijective G (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs), (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm⟩

private theorem radius_budget (N n r R : ℝ) (hn : 0 < n) (hle : n ≤ N)
    (hr : 0 < r) (hb : 4 * N * R ≤ r) :
    1 / (2 * N) < n⁻¹ ∧ R ≤ (n⁻¹ - 1 / (2 * N)) * (r / 2) := by
  have hp := hn.trans_le hle
  have h : N⁻¹ ≤ n⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hn hle
  constructor
  · exact lt_of_lt_of_le (by rw [← one_div]; gcongr; linarith) h
  · calc
      R ≤ (N⁻¹ - 1 / (2 * N)) * (r / 2) := by field_simp; linarith only [hb]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

/-- The same perturbation bound gives a local homeomorphism and
invertibility of its differential on the whole source ball. -/
theorem native_disc_inverse : nativeDiscInverseContract := by
  intro E _ _ _ _ f x D N r R hn hr _ hb hd hD ha hdf
  let c : ℝ≥0 := ⟨1 / (2 * N), by positivity⟩
  obtain ⟨hsmall, hrad⟩ := radius_budget N _ r R D.norm_symm_pos hD hr hb
  have hc : c < ‖(D.symm : E →L[ℂ] E)‖₊⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv]
    exact hsmall
  have hf : ApproximatesLinearOn f (D : E →L[ℂ] E) (ball x r) c := by
    intro y hy z hz
    exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun a h => (ha a h).differentiableAt) hdf hz hy
  let B := hf.toOpenPartialHomeomorph f (ball x r) (Or.inr hc) isOpen_ball
  have hx : x ∈ B.source := mem_ball_self hr
  have hleft : B.symm (f x) = x := B.left_inv hx
  refine ⟨B, rfl, rfl, ?_, hleft, ?_, ?_⟩
  · exact (closedBall_subset_closedBall hrad).trans
      (hf.closedBall_subset_target (Or.inr hc) isOpen_ball (half_pos hr).le
        (closedBall_subset_ball (half_lt_self hr)))
  · intro y hy
    have hz : B.symm y ∈ ball x r := B.map_target hy
    obtain ⟨L, hL⟩ := linear_perturbation D _ c hc (hdf _ hz)
    exact B.analyticAt_symm (i := L) hy (ha _ hz) hL
  · apply B.hasFDerivAt_symm (f' := D) (B.map_source hx)
    rw [B.left_inv hx]
    exact hd

end DifferentialGeometry.PDE.RicciFlow
end
