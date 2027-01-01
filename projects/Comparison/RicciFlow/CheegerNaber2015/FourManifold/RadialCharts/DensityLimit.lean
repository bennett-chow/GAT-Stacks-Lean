import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Volume
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.SobolevLimit

/-! The Riemannian Jacobian of a converging harmonic chart relative to the fixed
Lebesgue measure. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure DifferentialGeometry.Geometry
variable {n : ℕ} {r m L : ℝ}

/-- Evaluation of the volume density on a bilinear metric coefficient. -/
def coefficientJacobian (A : MetricCoefficients n) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin n => A (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)).det

theorem continuous_coefficientJacobian : Continuous (coefficientJacobian (n := n)) := by
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_id.clm_apply (continuous_const (y := EuclideanSpace.single i 1))).clm_apply
      (continuous_const (y := EuclideanSpace.single j 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem parameterVolumeDensity_eq_coefficientJacobian (x : Coordinates n) :
    parameterVolumeDensity g φ x = coefficientJacobian (pullbackMetricCoefficients g φ x) := by
  simp only [parameterVolumeDensity, coefficientJacobian, pullbackMetricCoefficients_apply,
    coefficient]

theorem IsChart.continuousOn_parameterVolumeDensity (h : IsChart g o r φ) :
    ContinuousOn (parameterVolumeDensity g φ) (ball 0 r) := by
  apply (continuous_coefficientJacobian.comp_continuousOn
    (contDiffOn_pullback_metric_coefficients g isOpen_ball h.smooth).continuousOn).congr
  exact fun x _ => parameterVolumeDensity_eq_coefficientJacobian x

theorem IsEllipticChart.parameterVolumeDensity_bounds (h : IsEllipticChart g m L o r φ)
    {x : Coordinates n} (hx : x ∈ ball 0 r) : m^n ≤ parameterVolumeDensity g φ x ∧
      parameterVolumeDensity g φ x ≤ L^n := by
  have he := PoissonHessian.normalized_paramDensity_bounds h.ellipticity hx
  have hJ := modelHaarScalarFactor_mul_paramDensity g φ x (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [hJ] at he
  simpa only [parameterVolumeDensity, coefficient, EuclideanSpace.basisFun_apply] using he

variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace (Coordinates n) (X i)]
  [∀ i, IsManifold (𝓡 n) ∞ (X i)] [∀ i, T2Space (X i)]
  {gᵢ : ∀ i, SmoothRiemannianMetric (𝓡 n) (X i)} {oᵢ : ∀ i, X i}
  {Φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (X i)}
  {h : ∀ i, IsEllipticChart (gᵢ i) m L (oᵢ i) r (Φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

theorem IsSobolevChartLimit.tendsto_density (H : IsSobolevChartLimit h σ G)
    (z : coordinateBall n r) :
    Tendsto (fun i => parameterVolumeDensity (gᵢ (σ i)) (Φ (σ i)) z) atTop
      (𝓝 (coefficientJacobian (G z))) := by
  simp_rw [parameterVolumeDensity_eq_coefficientJacobian]
  exact continuous_coefficientJacobian.continuousAt.tendsto.comp
    ((H.locallyUniform {z} isCompact_singleton).tendsto_at (mem_singleton z))

end DifferentialGeometry.HarmonicRadius
