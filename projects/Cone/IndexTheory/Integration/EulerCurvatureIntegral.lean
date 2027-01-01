import IndexTheory.Geometry.EulerIntegral4

/-!
# Compact curvature integrals in dimension four

Smoothness of the actual metric curvature gives integrability of each term of
its Euler density on compact sets. The separated-integral formula retains the
full-tensor normalization 32π². It does not assert Chern–Gauss–Bonnet.
-/

namespace IndexTheory

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure MeasureTheory Set

noncomputable section

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)

section ArbitraryMeasure

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] {K : Set M}

/-- The full squared Riemann tensor norm is integrable on every compact set. -/
theorem integrableOn_riemannNormSq_of_isCompact (hK : IsCompact K) :
    IntegrableOn (riemannNormSq g) K μ :=
  (riemannNormSq_contMDiff g).continuous.continuousOn.integrableOn_compact hK

/-- The squared Ricci tensor norm is integrable on every compact set. -/
theorem integrableOn_ricciNormSq_of_isCompact (hK : IsCompact K) :
    IntegrableOn (ricciNormSq g) K μ :=
  (ricciNormSq_contMDiff g).continuous.continuousOn.integrableOn_compact hK

/-- Scalar curvature squared is integrable on every compact set. -/
theorem integrableOn_metricScalar_sq_of_isCompact (hK : IsCompact K) :
    IntegrableOn (fun x => metricScalarAt g x ^ 2) K μ :=
  ((metricScalar_smooth g).continuous.pow 2).continuousOn.integrableOn_compact hK

/-- The Euler scalar density is integrable on compact sets for any measure
finite on compact sets. -/
theorem integrableOn_metricEulerDensity4_of_isCompact (hK : IsCompact K) :
    IntegrableOn (metricEulerDensity4 g) K μ :=
  (metricEulerDensity4_contMDiff g).continuous.continuousOn.integrableOn_compact hK

/-- On compact sets the curvature density integral splits into its three
integrable curvature terms. -/
theorem integralOn_metricEulerDensity4_eq_curvature_integrals (hK : IsCompact K) :
    (∫ x in K, metricEulerDensity4 g x ∂μ) =
      ((∫ x in K, riemannNormSq g x ∂μ) -
        4 * (∫ x in K, ricciNormSq g x ∂μ) +
        (∫ x in K, metricScalarAt g x ^ 2 ∂μ)) / (32 * Real.pi ^ 2) := by
  have hRm := integrableOn_riemannNormSq_of_isCompact g (μ := μ) hK
  have hRic := integrableOn_ricciNormSq_of_isCompact g (μ := μ) hK
  have hScal := integrableOn_metricScalar_sq_of_isCompact g (μ := μ) hK
  have hSub : IntegrableOn (fun x => riemannNormSq g x - 4 * ricciNormSq g x) K μ :=
    hRm.sub (hRic.const_mul 4)
  simp only [metricEulerDensity4, eulerDensity4, eulerPolynomial4]
  rw [integral_div, integral_add hSub hScal,
    integral_sub hRm (hRic.const_mul 4), integral_const_mul]

end ArbitraryMeasure

section RiemannianVolume

variable [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the constructed Euler form splits into the actual full
Riemann, Ricci and scalar curvature integrals, with coefficient 1/(32π²). -/
theorem EulerForm.integralTopFormOn_four_eq_curvature_integrals
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    {K : Set M} (hK : IsCompact K) :
    integralTopFormOn g o (EulerForm.four g o) K =
      ((∫ x in K, riemannNormSq g x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) -
        4 * (∫ x in K, ricciNormSq g x
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) +
        (∫ x in K, metricScalarAt g x ^ 2
          ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g)) /
            (32 * Real.pi ^ 2) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simp only [integralTopFormOn, EulerForm.topFormDensity_four]
  exact integralOn_metricEulerDensity4_eq_curvature_integrals g hK

end RiemannianVolume
end
end IndexTheory
