import Continuation.SignatureVolumeIntegral.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! Full support of the unchanged original Riemannian volume. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original partition-defined volume is positive on every nonempty open set. -/
theorem riemannianVolumeMeasure_isOpenPosMeasure (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [riemannianVolumeMeasure_eq_riemannianVolume g]
  infer_instance

end DifferentialGeometry.Integral.Measure
