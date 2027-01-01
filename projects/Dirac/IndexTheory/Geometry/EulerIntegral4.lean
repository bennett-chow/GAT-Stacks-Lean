import IndexTheory.Geometry.EulerForm4
import IndexTheory.Integration.TopFormIntegral

/-!
# Integrating the four-dimensional Euler form

These are geometric curvature-integral identities for the constructed Euler
form. They do not yet identify that integral, plus its boundary transgression,
with the independent homological Euler characteristic.
-/

namespace IndexTheory.EulerForm

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure MeasureTheory Set

noncomputable section

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
  (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)

@[simp]
theorem topFormDensity_four (x : M) :
    topFormDensity g o (four g o) x = metricEulerDensity4 g x := by
  apply congrFun (topFormDensity_unique g o (four g o) (metricEulerDensity4 g) _) x
  intro y
  rw [four_apply, fourAt_eq_curvatureDensity]

variable [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the actual Levi–Civita Pfaffian equals the normalized
full-tensor curvature integral over the same subset. -/
theorem integralTopFormOn_four (K : Set M) :
    integralTopFormOn g o (four g o) K =
      (∫ x in K, riemannNormSq g x - 4 * ricciNormSq g x + metricScalarAt g x ^ 2
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) /
          (32 * Real.pi ^ 2) := by
  simp only [integralTopFormOn, topFormDensity_four, metricEulerDensity4,
    eulerDensity4, eulerPolynomial4]
  exact integral_div _ _

/-- Smoothness supplies integrability of the curvature density on compact sets. -/
theorem integrableOn_metricEulerDensity4 {K : Set M} (hK : IsCompact K) :
    IntegrableOn (metricEulerDensity4 g) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (metricEulerDensity4_contMDiff g).continuous.continuousOn.integrableOn_compact hK

/-- In the Ricci-flat case the full tensor norm carries the coefficient 32π². -/
theorem integralTopFormOn_four_of_ricciFlat (hRic : IsRicciFlat g) (K : Set M) :
    integralTopFormOn g o (four g o) K =
      (∫ x in K, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) /
          (32 * Real.pi ^ 2) := by
  simp only [integralTopFormOn, topFormDensity_four,
    metricEulerDensity4_eq_riemannNormSq_of_ricci_eq_zero g _ (hRic _)]
  exact integral_div _ _

end
end IndexTheory.EulerForm
