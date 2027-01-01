import IndexTheory.Geometry.EigenformDerivativeBoundsOdd3
import IndexTheory.Geometry.MetricHodgeStarEndomorphism
import IndexTheory.Geometry.SignatureComplex4

/-! # Covariant jet bounds for the metric Hodge stars in dimension four -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
open EigenDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The pointwise star of the alternating part of a covariant `k`-tensor. -/
private def hodgeTensorLinear {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)) (x : M) :
    TensorRSSpace 0 k I x →ₗ[ℝ] TensorRSSpace 0 l I x where
  toFun T := outTensor x (A x (altPart x T))
  map_add' T T' := by
    rw [altPart_add, map_add, outTensor_add]
  map_smul' c T := by
    rw [altPart_smul, map_smul, outTensor_smul, RingHom.id_apply]

/-- The pointwise star as a continuous linear map of tensor fibres. -/
private def hodgeTensorMap {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)) (x : M) :
    TensorRSSpace 0 k I x →L[ℝ] TensorRSSpace 0 l I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace 0 k I x) :=
    Tensor0SBundle.tensorRSSpace_finiteDimensional 0 k x
  haveI : T2Space (TensorRSSpace 0 l I x) := by
    unfold TensorRSSpace
    exact ContinuousLinearMap.instT2Space
  LinearMap.toContinuousLinearMap (hodgeTensorLinear A x)

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

omit [T2Space M] in
/-- `hodgeTensorMap` applied to a smooth tensor is the tensor of the smooth star of its alternating part,
for any smooth form operator `st` agreeing pointwise with the fibre map `A`. -/
private theorem hodgeTensorMap_apply_section {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = A x (α x)) (S : SmoothCcTensor g 0 k) (x : M) :
    hodgeTensorMap A x (S.toSection x) =
      (smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection x := by
  change outTensor x (A x (altPart x (S.toSection x))) =
    outTensor x (st (smoothTensorAlternatingForm g S) x)
  rw [hst]
  rfl

/-- **The Hodge star as a smooth `Hom` field** of covariant tensors. -/
private def hodgeTensorField {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = A x (α x)) :
    HomTensorRSField (E := E) (M := M) 0 k l I where
  toFun x := hodgeTensorMap A x
  contMDiff_toFun :=
    contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (V₁ := fun x : M => TensorRSSpace 0 k I x) (V₂ := fun x : M => TensorRSSpace 0 l I x)
      (φ := fun x : M => hodgeTensorMap A x) (fun Y => by
        let S : SmoothCcTensor g 0 k := ⟨Y, HasCompactSupport.of_compactSpace _⟩
        have h : (fun x => TotalSpace.mk' (TensorRSModel 0 l ℝ E)
            (E := fun z : M => TensorRSSpace 0 l I z) x (hodgeTensorMap A x (Y x))) =
            fun x => TotalSpace.mk' (TensorRSModel 0 l ℝ E)
              (E := fun z : M => TensorRSSpace 0 l I z) x
              ((smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection x) := by
          funext x
          rw [← hodgeTensorMap_apply_section g A st hst S x]
        rw [h]
        exact (smoothFormToTensor g (st (smoothTensorAlternatingForm g S))).toSection.contMDiff)

/-- The `Hom` field acts on smooth forms as the smooth star. -/
private theorem hodgeTensorField_apply_form {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = A x (α x)) (α : DifferentialForm I M k) :
    homTensorRSFieldApply (I := I) (M := M) g 0 k l (hodgeTensorField g A st hst)
        (smoothFormToTensor g α) = smoothFormToTensor g (st α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [homTensorRSFieldApply_toSection]
  change hodgeTensorMap A x ((smoothFormToTensor g α).toSection x) = _
  rw [hodgeTensorMap_apply_section g A st hst, smoothTensorAlternatingForm_smoothFormToTensor]


variable [I.Boundaryless]

private theorem star_jet_bound {k l : ℕ}
    (A : ∀ x : M, (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))
    (st : DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M l)
    (hst : ∀ α x, st α x = A x (α x)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M k) (x : M),
      riemannianFiberNormSq g 0 (l + j) x
        ((iteratedCovGrad g 0 l j (smoothFormToTensor g (st α))).toSection x) ≤
      C * ∑ i ∈ Finset.range (j + 1), riemannianFiberNormSq g 0 (k + i) x
        ((iteratedCovGrad g 0 k i (smoothFormToTensor g α)).toSection x) := by
  obtain ⟨C, hC, hb⟩ := exists_homTensorRSFieldApply_iteratedCovGrad_window_bound
    g 0 k l (hodgeTensorField g A st hst)
  refine ⟨C j, hC j, fun α x => ?_⟩
  simpa only [hodgeTensorField_apply_form] using hb (smoothFormToTensor g α) j x

private def starAtLinear {k l : ℕ} (hkl : k + l = 4) (x : M) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) where
  toFun := metricHodgeStarAt hkl g o x
  map_add' := metricHodgeStarAt_add hkl g o x
  map_smul' a α := metricHodgeStarAt_smul hkl g o x a α

private def volumeAtLinear (x : M) :
    (TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ) where
  toFun α := α ![] • metricVolumeFormAt g o x
  map_add' α β := by simp only [ContinuousAlternatingMap.add_apply, add_smul]
  map_smul' a α := by simp only [ContinuousAlternatingMap.smul_apply, smul_smul, smul_eq_mul, RingHom.id_apply]

/-- Uniform covariant jet control for the actual metric Hodge star on zero-forms. -/
theorem exists_metricHodgeStarZeroForm4_covariantDerivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 0) (x : M),
      riemannianFiberNormSq g 0 (4 + j) x
        ((iteratedCovGrad g 0 4 j (smoothFormToTensor g (metricHodgeStarZeroForm4 g o α))).toSection x) ≤
      C * ∑ i ∈ Finset.range (j + 1), riemannianFiberNormSq g 0 (0 + i) x
        ((iteratedCovGrad g 0 0 i (smoothFormToTensor g α)).toSection x) :=
  star_jet_bound g (volumeAtLinear g o) (metricHodgeStarZeroForm4 g o)
    (fun α x => metricHodgeStarZeroForm4_apply g o α x) j

/-- Uniform covariant jet control for the actual metric Hodge star on one-forms. -/
theorem exists_metricHodgeStarOneForm_covariantDerivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 1) (x : M),
      riemannianFiberNormSq g 0 (3 + j) x
        ((iteratedCovGrad g 0 3 j (smoothFormToTensor g (metricHodgeStarOneForm g o α))).toSection x) ≤
      C * ∑ i ∈ Finset.range (j + 1), riemannianFiberNormSq g 0 (1 + i) x
        ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x) :=
  star_jet_bound g (starAtLinear g o (k := 1) (l := 3) rfl) (metricHodgeStarOneForm g o).toLinearMap
    (fun α x => metricHodgeStarOneForm_apply g o α x) j

/-- Uniform covariant jet control for the actual metric Hodge star on two-forms. -/
theorem exists_metricHodgeStarTwoForm_covariantDerivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 (2 + j) x
        ((iteratedCovGrad g 0 2 j (smoothFormToTensor g (metricHodgeStarTwoForm g o α))).toSection x) ≤
      C * ∑ i ∈ Finset.range (j + 1), riemannianFiberNormSq g 0 (2 + i) x
        ((iteratedCovGrad g 0 2 i (smoothFormToTensor g α)).toSection x) :=
  star_jet_bound g (starAtLinear g o (k := 2) (l := 2) rfl) (metricHodgeStarTwoForm g o).toLinearMap
    (fun α x => metricHodgeStarTwoForm_apply g o α x) j

end IndexTheory.Analysis
