import IndexTheory.Geometry.MetricFormTensorPairing
import IndexTheory.Integration.MetricFormL2Pairing
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-! # The zero-form L² pairing in every dimension -/
noncomputable section
set_option autoImplicit false
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical exterior L² pairing in degree zero is integration of the
product of the actual corresponding functions, also in dimension zero. -/
theorem metricFormL2Inner_zeroForm (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 0) :
    metricFormL2Inner g α β = ∫ x, toFunction α x * toFunction β x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold metricFormL2Inner
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change metricExteriorInnerAt g x (α x) (β x) = toFunction α x * toFunction β x
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := factorial_mul_metricExteriorInnerAt g x b hb (α x) (β x)
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Fintype.sum_unique] at h
  rw [h]
  change (α x) _ * (β x) _ = (α x) _ * (β x) _
  congr 1 <;> congr 1 <;> funext i <;> exact Fin.elim0 i

end IndexTheory
