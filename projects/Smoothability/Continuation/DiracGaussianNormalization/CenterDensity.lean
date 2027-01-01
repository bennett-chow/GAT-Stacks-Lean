import Continuation.DiracGaussianNormalization.GramMeasure
import Continuation.DiracNormalDensity.ParametricDensity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-! Calibration at the center of the actual metric-coframe exponential map. -/

noncomputable section
open Bundle MeasureTheory IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I M) (x : M) (q : MetricTangentCoframe g x)

/-- The center density is the Gram density of the original model basis, not an assigned unit. -/
theorem paramDensity_metricCoframe_exp_zero :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    paramDensity g (fun v => riemannianExp I M x ((q.toContinuousLinearEquiv g).symm v)) 0 =
      Real.sqrt (Matrix.gram ℝ (Tensor.Coordinates.chartModelBasis E)).det := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let L := (q.toContinuousLinearEquiv g).symm
  have hL : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) L 0 L.toContinuousLinearMap :=
    hasMFDerivAt_iff_hasFDerivAt.mpr L.toContinuousLinearMap.hasFDerivAt
  have hExp : HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) (L 0)
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap := by
    have hzero : L (0 : E) = 0 := L.map_zero
    rw [hzero]
    exact hasMFDerivAt_riemannianExp_zero (I := I) x
  have hD (v : E) : mfderiv 𝓘(ℝ, E) I
      (fun u => riemannianExp I M x (L u)) 0 v = L v := by
    have hh := congrArg (fun A => A v) (hExp.comp 0 hL).mfderiv
    exact hh
  have hGram : paramGramMatrix g (fun v => riemannianExp I M x (L v)) 0 =
      Matrix.gram ℝ (Tensor.Coordinates.chartModelBasis E) := by
    ext i j
    let B : M → E → E → ℝ := fun y u v => g.inner y u v
    change B (riemannianExp I M x (L 0))
      (mfderiv 𝓘(ℝ, E) I (fun v => riemannianExp I M x (L v)) 0
        ((Tensor.Coordinates.chartModelBasis E) i))
      (mfderiv 𝓘(ℝ, E) I (fun v => riemannianExp I M x (L v)) 0
        ((Tensor.Coordinates.chartModelBasis E) j)) = _
    have hcenter : riemannianExp I M x (L 0) = x := by rw [map_zero, riemannianExp_zero]
    rw [hD, hD, hcenter]
    exact q.inner_symm_continuousLinearEquiv g _ _
  rw [paramDensity_apply, hGram]

private local instance modelBorel : MeasurableSpace E := borel E
private local instance modelBorelSpace : BorelSpace E := ⟨rfl⟩

/-- The original center density times the original model Haar measure is metric Lebesgue volume. -/
theorem paramDensity_metricCoframe_exp_zero_smul_modelHaar :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ENNReal.ofReal
      (paramDensity g (fun v => riemannianExp I M x ((q.toContinuousLinearEquiv g).symm v)) 0) •
        modelHaar (E := E) = volume := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  rw [paramDensity_metricCoframe_exp_zero]
  exact (Tensor.Coordinates.chartModelBasis E).sqrt_det_gram_smul_addHaar

end DifferentialGeometry.Integral.Measure
