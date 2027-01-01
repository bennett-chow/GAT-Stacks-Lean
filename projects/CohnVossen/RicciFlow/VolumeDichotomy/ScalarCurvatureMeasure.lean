/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Positive scalar-curvature measure under change of surface coordinates -/

noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : BorelSpace N := ⟨rfl⟩

/-- Riemannian volume weighted by the positive part of scalar curvature. -/
def positiveScalarCurvatureMeasure (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Measure M :=
  (riemannianVolumeMeasure 𝓘(ℝ, E) M g).withDensity (fun x => ENNReal.ofReal (metricScalarAt g x))

/-- Changing both the surface and its chart model transports its scalar-curvature measure. -/
theorem positiveScalarCurvatureMeasure_pullback
    [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    positiveScalarCurvatureMeasure (Diffeomorph.pullbackMetricCross g e) =
      (positiveScalarCurvatureMeasure g).map (e.symm : N → M) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hsc (x : M) := CheegerGromovCompactness.metricScalar_cross g e x
  have hm : Measurable (fun x : M => ENNReal.ofReal (metricScalarAt g (e x))) :=
    ENNReal.measurable_ofReal.comp ((metricScalar_smooth g).continuous.comp e.continuous).measurable
  ext s hs
  unfold positiveScalarCurvatureMeasure
  simp only [hsc, riemannianVolumeMeasure_pullback_cross, withDensity_apply _ hs,
    setLIntegral_map hs hm e.symm.continuous.measurable,
    Measure.map_apply e.symm.continuous.measurable hs,
    withDensity_apply _ (e.symm.continuous.measurable hs), e.apply_symm_apply]

end RicciFlow.VolumeDichotomy
