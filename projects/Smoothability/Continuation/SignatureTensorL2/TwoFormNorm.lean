import Continuation.SignatureTensorL2.SmoothForms
import Continuation.SignatureTensorL2.DenseEmbedding
import Continuation.SignatureResidualIntegral.MetricIntegral

/-! Exact norm of genuine smooth two-forms in the original tensor Hilbert completion. -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace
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

omit [T2Space M] in
private theorem lowering_smooth_twoForm_toModel (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (x : M) :
    lowerAllUpperIndices g 0 2 x ((smoothFormToTensor g α).toFun x) =
      Tensor0SSpace.toModel (α x).toContinuousMultilinearMap := by
  have hsep (w : Fin 0 → E) : separableFormAt g x 0 w =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
    ext v
    simp [separableFormAt_apply]
  ext v
  rw [lowerAllUpperIndices_apply, hsep]
  change ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight
      (α x).toContinuousMultilinearMap)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) 1)
      (fun j : Fin 2 => v (Fin.natAdd 0 j)) = _
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  change (α x) (fun j => v (Fin.natAdd 0 j)) = (α x) v
  congr 1
  funext j
  congr 1
  exact Fin.ext (Nat.zero_add _)

omit [T2Space M] in
/-- The original smooth-form embedding has exactly the original ordered two-form energy. -/
theorem tensorInnerPointwise_smoothFormToTensor (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 2) (x : M) :
    tensorInnerPointwise g 0 2 x ((smoothFormToTensor g α).toFun x)
        ((smoothFormToTensor g β).toFun x) =
      (twoFormMetricData g x).inner (α x) (β x) := by
  rw [tensorInnerPointwise, lowering_smooth_twoForm_toModel, lowering_smooth_twoForm_toModel]
  exact (covariantTensorInnerPointwise_toModel_eq_inner0S g x 2
    (α x).toContinuousMultilinearMap (β x).toContinuousMultilinearMap).trans
      (twoFormMetricData_inner g x (α x) (β x)).symm

/-- The norm is the norm of the specified completion, integrating the specified tensor
energy and specified original volume, with no rescaling. -/
theorem norm_sq_smoothFormToTensor_coe (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) :
    ‖(smoothFormToTensor g α : TensorL2 0 2 g)‖ ^ 2 =
      ∫ x, (twoFormMetricData g x).inner (α x) (α x) ∂riemannianVolumeMeasure I M g := by
  rw [UniformSpace.Completion.norm_coe, SmoothCcTensor.norm_def, tensorL2Norm,
    Real.sq_sqrt (tensorL2Inner_nonneg g 0 2 _)]
  unfold tensorL2Inner
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => tensorInnerPointwise_smoothFormToTensor g α α x)

/-- Pointwise bounds now give norm bounds in the actual tensor Hilbert completion. -/
theorem norm_sq_smoothFormToTensor_coe_le (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 2) (B : ℝ)
    (hB : ∀ x, (twoFormMetricData g x).inner (α x) (α x) ≤ B) :
    ‖(smoothFormToTensor g α : TensorL2 0 2 g)‖ ^ 2 ≤
      B * (riemannianVolumeMeasure I M g univ).toReal := by
  rw [norm_sq_smoothFormToTensor_coe]
  exact integral_twoFormMetric_self_le_of_pointwise g α.contMDiff_toFun.continuous B hB

end IndexTheory.Analysis
