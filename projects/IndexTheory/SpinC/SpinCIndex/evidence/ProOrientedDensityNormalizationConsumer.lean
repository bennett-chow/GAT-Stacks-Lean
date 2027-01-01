import SpinCIndex.evidence.ProChernCurvatureNormalizationConsumer
import IndexTheory.Index.MetricPontryaginForm
import IndexTheory.Integration.TopFormIntegral

/-! Pointwise conversion to the existing oriented top-form density. The original
absolute orientation and determinant/Chern representative comparison remain
explicit primary geometric data; no signature or integral class is used. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProChernCurvatureNormalizationConsumer
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProOrientedDensityNormalizationConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- The actual heat-curvature scalar is the SAME oriented characteristic-form
density, provided the supplied basis is calibrated to the original metric
volume and c=iF/(2*pi) holds for the same determinant representative. -/
theorem originalCurvatureDensity_eq_topFormDensity
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (cForm : DifferentialForm I M 2) (x : M)
    (F : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hvol : metricVolumeFormAt g o x b = 1)
    (hF : ∀ w : Fin 2 → TangentSpace I x,
      F w = -(((2 * Real.pi : ℝ) : ℂ) * Complex.I) * (cForm x w : ℂ)) :
    -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi^2) - metricPontryaginFourForm g x b / 24 =
      topFormDensity g o
        ((1 / 8 : ℝ) • wedge cForm cForm - (1 / 24 : ℝ) • metricPontryaginFourForm g) x := by
  rw [topFormDensity_apply_eq_div g o _ x b, hvol, div_one]
  simp only [DifferentialForm.sub_apply, DifferentialForm.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi^2) - metricPontryaginFourForm g x b / 24 =
    (1 / 8 : ℝ) * ContinuousAlternatingMap.wedgeProduct (cForm x) (cForm x)
        (ContinuousLinearMap.mul ℝ ℝ) b + (-1 : ℝ) * ((1 / 24 : ℝ) * metricPontryaginFourForm g x b)
  rw [normalizedDeterminantCurvature_wedge F (cForm x) hF b]
  ring

#check @originalCurvatureDensity_eq_topFormDensity
#print axioms originalCurvatureDensity_eq_topFormDensity
end IndexTheory.SpinCIndex.ProOrientedDensityNormalizationConsumer
