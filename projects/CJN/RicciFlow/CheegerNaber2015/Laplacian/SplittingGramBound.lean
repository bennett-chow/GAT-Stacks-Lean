/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.BoundedGradientGramIntegrability
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# The squared Gram error on a splitting ball

Positive finite ball volume converts the normalized nonnegative integral in
Definition 1.20 into the ordinary integral required by the higher order estimates.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The squared Gram error of a splitting map is integrable, with strict
ordinary integral bound equal to the tolerance squared times the ball volume. -/
theorem IsComponentSplittingOnBall.integral_gram_error_sq_lt
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) (a b : Fin k) :
    let U := riemannianBallOf g o r
    let μ := riemannianVolumeMeasure I M g
    let F := fun x => (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
      if a = b then 1 else 0) ^ 2
    IntegrableOn F U μ ∧ (∫ x in U, F x ∂μ) < ε ^ 2 * μ.real U := by
  let U := riemannianBallOf g o r
  let μ := riemannianVolumeMeasure I M g
  let F := fun x => (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
    if a = b then 1 else 0) ^ 2
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hi : IntegrableOn F U μ := integrableOn_gradient_inner_sub_sq_of_bounded g hU
    h.mass_ne_top.lt_top (h.smooth a) (h.smooth b) (by linarith [h.tolerance_pos])
    (h.gradient a) (h.gradient b) _
  refine ⟨hi, ?_⟩
  have hlt := ENNReal.mul_lt_mul_right h.mass_ne_zero h.mass_ne_top (h.gram a b)
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h.mass_ne_zero h.mass_ne_top, one_mul] at hlt
  change (∫ x in U, F x ∂μ) < _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hi.1]
  have hr := (ENNReal.toReal_lt_toReal (hlt.trans_le le_top).ne
    (ENNReal.mul_ne_top h.mass_ne_top ENNReal.ofReal_ne_top)).2 hlt
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ε), measureReal_def,
    mul_comm] using hr

end DifferentialGeometry
