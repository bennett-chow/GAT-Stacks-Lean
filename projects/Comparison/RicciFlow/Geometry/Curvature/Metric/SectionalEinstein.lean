/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
import DifferentialGeometry.Geometry.Curvature.Metric.ConstantRicci

/-!
# Fixed sectional curvature and its Ricci contraction

The sectional curvature hypothesis specifies the same real constant throughout.
Dependent pairs contribute zero to both the curvature numerator and Gram
determinant, so the all-pair tensor formula has no missing degenerate case.
-/

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Gram determinant vanishes on every linearly dependent tangent pair. -/
theorem sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hdep : ¬ LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvatureDenominator g x v w = 0 := by
  have hnonneg := Riemannian.sectionalCurvatureDenominator_nonneg g x v w
  have hnotpos : ¬ 0 < Riemannian.sectionalCurvatureDenominator g x v w := by
    intro hpos
    exact hdep (Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      g x v w hpos)
  exact le_antisymm (le_of_not_gt hnotpos) hnonneg

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]

/-- Fixed sectional curvature on genuine planes is equivalent to the all-pair numerator law. -/
theorem sectionalCurvature_eq_iff_metricRm04StandardAt
    (g : SmoothRiemannianMetric I M) (c : ℝ) :
    (∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = c) ↔
      ∀ x (v w : TangentSpace I x), metricRm04StandardAt g x v w w v =
        c * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
  constructor
  · intro hsec x v w
    by_cases hLI : LinearIndependent ℝ ![v, w]
    · have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
        simpa only [Riemannian.sectionalCurvatureDenominator_def] using
          Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
      have hcurv := hsec x v w hLI
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
      simpa only [pow_two] using (div_eq_iff hden.ne').mp hcurv
    · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hLI]
      have hden := sectionalCurvatureDenominator_eq_zero_of_not_linearIndependent g x v w hLI
      simp only [Riemannian.sectionalCurvatureDenominator_def, pow_two] at hden
      rw [hden, mul_zero]
  · intro hnum x v w hLI
    have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
      simpa only [Riemannian.sectionalCurvatureDenominator_def] using
        Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hnum]
    simpa only [pow_two] using mul_div_cancel_right₀ c hden.ne'

variable [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]

/-- Constant sectional curvature contracts to the actual Ricci tensor with the exact constant. -/
theorem ricciTensor_of_sectionalCurvature_eq
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hsec : ∀ x (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = c)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor g x v w = ((Module.finrank ℝ E : ℝ) - 1) * c * g.inner x v w :=
  ricci_of_sec g c ((sectionalCurvature_eq_iff_metricRm04StandardAt g c).mp hsec) x v w

end DifferentialGeometry.Geometry.Curvature
