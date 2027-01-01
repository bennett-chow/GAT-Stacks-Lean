import IndexTheory.Geometry.EulerDensity4
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Strict positivity of actual full curvature energy -/
noncomputable section
open Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite full curvature energy is strictly positive precisely when the actual
curvature tensor is nonzero somewhere. This applies in particular once ALE
integrability has been obtained from metric decay. -/
theorem integral_riemannNormSq_pos_iff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (hRm : Integrable (riemannNormSq g)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g)) :
    (0 < ∫ x : M, riemannNormSq g x
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) ↔
      ∃ x : M, metricRm04At g x ≠ 0 := by
  let _ := riemannianVolumeMeasure_isOpenPosMeasure g
  constructor
  · intro h
    by_contra hn
    have hzero (x : M) : metricRm04At g x = 0 := by
      by_contra hx
      exact hn ⟨x,hx⟩
    have hz : riemannNormSq g = fun _ => 0 := by
      funext x
      exact (normSq0S_eq_zero_iff g x 4 _).mpr (hzero x)
    rw [hz,integral_zero] at h
    exact (lt_irrefl 0) h
  · rintro ⟨x,hx⟩
    exact integral_pos_of_integrable_nonneg_nonzero
      (riemannNormSq_contMDiff g).continuous hRm
      (fun y => normSq0S_nonneg g y 4 _)
      (fun h => hx ((normSq0S_eq_zero_iff g x 4 _).mp h))

end IndexTheory
