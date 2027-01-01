import Continuation.DiracGaussianNormalization.CenterDensity
import Continuation.DiracGaussianNormalization.Gaussian

/-! The normalized heat Gaussian for the original center-weighted model measure. -/

noncomputable section
open Bundle MeasureTheory IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I M) (x : M) (q : MetricTangentCoframe g x)

private local instance gaussianBorel : MeasurableSpace E := borel E
private local instance gaussianBorelSpace : BorelSpace E := ⟨rfl⟩

/-- The actual center-weighted model measure gives the standard heat Gaussian mass one. -/
theorem integral_heat_gaussian_center_modelHaar :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ {t : ℝ}, 0 < t →
    let μ := ENNReal.ofReal
      (paramDensity g (fun v => riemannianExp I M x ((q.toContinuousLinearEquiv g).symm v)) 0) •
        modelHaar (E := E)
    let G := fun v : E => (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖v‖ ^ 2 / (4 * t))
    Integrable G μ ∧ ∫ v, G v ∂μ = 1 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro t ht
  rw [paramDensity_metricCoframe_exp_zero_smul_modelHaar]
  exact ⟨GaussianFourier.integrable_heat_gaussian ht, GaussianFourier.integral_heat_gaussian ht⟩

end DifferentialGeometry.Integral.Measure
