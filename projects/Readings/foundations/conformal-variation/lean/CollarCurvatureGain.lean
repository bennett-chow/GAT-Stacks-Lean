/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CurvatureRounding

/-!
# Strict curvature gain in the open collar

For the fixed cap profile the second height derivative is strictly negative at
each interior point. Thus the two quantitative improvements in the pinned
rounding theorem give strict inequalities on the same actual metric.
-/

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.StandardCap
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Surgery

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A single collar works for every input within the stated two-derivative
tolerance of the reference cylinder. At every interior point both curvatures
increase, even though the gain tends to zero at the retained edge. -/
theorem exists_strictly_improving_collar :
    ∃ A : ℝ, 0 < A ∧ 2 * A < 1 / 2 ∧
      ∀ h : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) (roundingCollar A),
        metricDerivENormSupOn univ 2 h (roundingReference A) (roundingReference A) <
          ENNReal.ofReal (1 / 100000000 : ℝ) →
        ∀ x : roundingCollar A,
          metricScalarAt h x < metricScalarAt (roundingMetric A h) x ∧
            leastCurvatureOperatorEigenvalueAt h x (metricAlgebraicCurvatureTensorAt h x) <
              leastCurvatureOperatorEigenvalueAt (roundingMetric A h) x
                (metricAlgebraicCurvatureTensorAt (roundingMetric A h) x) := by
  obtain ⟨A, hA, hAsmall, _, hprofile, _, hgain⟩ :=
    exists_curvature_rounding_collar (η := 1 / 10000) (by norm_num) le_rfl
  refine ⟨A, hA, hAsmall, ?_⟩
  intro h hclose x
  obtain ⟨_, _, hd, _⟩ := hprofile (x : S2 × ℝ).2 x.property
  obtain ⟨hscalar, hleast⟩ := hgain h hclose x
  constructor <;> linarith

end RicciFlow.Surgery
