import Continuation.SignatureAlternatingL2.FormRange
import Continuation.SignatureTensorL2.TwoFormNorm

/-! Exact two-form energy in the original alternating Hilbert range. -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The range inner product is exactly the original ordered two-form integral. -/
theorem smoothFormToAlternatingL2_twoForm_inner (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2 g 2 β⟫_ℝ =
      ∫ x, (twoFormMetricData g x).inner (α x) (β x) ∂riemannianVolumeMeasure I M g := by
  change ⟪(smoothFormToTensor g α : TensorL2 0 2 g),
    (smoothFormToTensor g β : TensorL2 0 2 g)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => tensorInnerPointwise_smoothFormToTensor g α β x)

/-- The squared norm uses the original tensor energy and original volume. -/
theorem norm_sq_smoothFormToAlternatingL2 (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) :
    ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 =
      ∫ x, (twoFormMetricData g x).inner (α x) (α x) ∂riemannianVolumeMeasure I M g :=
  norm_sq_smoothFormToTensor_coe g α

/-- Pointwise energy bounds control the norm in the actual alternating range. -/
theorem norm_sq_smoothFormToAlternatingL2_le (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (B : ℝ)
    (hB : ∀ x, (twoFormMetricData g x).inner (α x) (α x) ≤ B) :
    ‖smoothFormToAlternatingL2 g 2 α‖ ^ 2 ≤
      B * (riemannianVolumeMeasure I M g univ).toReal :=
  norm_sq_smoothFormToTensor_coe_le g α B hB

end IndexTheory.Analysis
