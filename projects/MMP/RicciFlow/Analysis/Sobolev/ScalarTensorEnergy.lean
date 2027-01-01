/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm

/-!
# Scalar energy in the rank-zero tensor core

The native tensor H¹ pairing at rank zero is the scalar L² pairing plus
the actual Riemannian gradient pairing, with coefficient one.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem rankZero_model_inner (g : SmoothRiemannianMetric I M) (x : M)
    (S T : TensorRSModel 0 0 ℝ E) :
    tensorInnerPointwise g 0 0 x S T =
      (S (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1)
        Fin.elim0) *
      (T (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1)
        Fin.elim0) := by
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_zero_arity, lowerAllUpperIndices_apply,
    lowerAllUpperIndices_apply]
  have hunit : (separableFormAt g x 0
      (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i))) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1 := by
    apply ContinuousMultilinearMap.ext
    intro w
    rw [separableFormAt_apply]
    simp
  rw [hunit]
  rfl

private theorem rankZero_model_eval (x : M) (S : TensorRSSpace 0 0 I x) :
    (TensorRSSpace.toModel S
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1))
        Fin.elim0 =
      tensor0Iso I M x (S (Tensor0SField.one0 (I := I) (M := M) ∞ x)) := by
  have hunit : Tensor0SSpace.toModel (Tensor0SField.one0 (I := I) (M := M) ∞ x) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [Tensor0SSpace.toModel_apply_model_vector]
    exact Tensor0SField.one0_apply ∞ x _
  rw [← hunit, TensorRSSpace.toModel_apply_toModel]
  change Tensor0SSpace.toModel (S (Tensor0SField.one0 (I := I) (M := M) ∞ x)) Fin.elim0 =
    Tensor0SSpace.toModel (S (Tensor0SField.one0 (I := I) (M := M) ∞ x)) 0
  exact congrArg _ (Subsingleton.elim _ _)

variable [I.Boundaryless] [T2Space M]

private theorem rankZero_derivative_eval (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) (x : M) (v : E) :
    (TensorRSSpace.toModel (tensorCovDerivAt g 0 0 S x v)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1))
        Fin.elim0 =
      mfderiv I 𝓘(ℝ, ℝ) (TensorRSField.scalar0 S.toSection) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) := by
  rw [rankZero_model_eval, tensorCovDerivAt_def,
    tensorRSCovariantDerivative_apply I M 0 0 (LeviCivita g)
      S.toSection (Tensor0SField.one0 (I := I) (M := M) ∞)]
  have hunit : scalarFn I M (fun y : M => Tensor0SField.one0 (I := I) (M := M) ∞ y) =
      fun _ : M => (1 : ℝ) := by
    funext y
    rw [scalarFn_eq_apply_zero]
    exact Tensor0SField.one0_apply ∞ y _
  have hzero : tensor0SCovariantDerivative I M 0 (LeviCivita g)
      (fun y : M => Tensor0SField.one0 (I := I) (M := M) ∞ y) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) = 0 := by
    rw [tensor0SCovariantDerivative_apply_zero, hunit]
    simp [mvfderiv]
  rw [hzero, map_zero, sub_zero, tensor0SCovariantDerivative_apply_zero,
    ContinuousLinearEquiv.apply_symm_apply]
  have hscalar : scalarFn I M
      (fun y : M => S.toSection y (Tensor0SField.one0 (I := I) (M := M) ∞ y)) =
        TensorRSField.scalar0 S.toSection := by
    funext y
    rw [scalarFn_eq_apply_zero]
    unfold TensorRSField.scalar0 TensorRSField.rs0
    simp only [Tensor0SField.toScalarField, tensorRSField_applyInput_apply]
    rw [Tensor0SSpace.toModel_apply_model_vector]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hscalar]
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem inverseGram_pairing (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      (gramMatrixAt g x)⁻¹ i j *
        (g.inner x u ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
        g.inner x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) v)) =
      g.inner x u v := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  let w (i : Fin (Module.finrank ℝ E)) := e.symm (b i)
  let c := b.repr (e v)
  let β (i : Fin (Module.finrank ℝ E)) := g.inner x (w i) v
  have hv : ∑ i, c i • w i = v := by
    calc
      ∑ i, c i • w i = e.symm (∑ i, c i • b i) := by
        simp only [map_sum, map_smul]
        rfl
      _ = v := by
        change e.symm (∑ i, (b.repr (e v)) i • b i) = v
        rw [b.sum_repr, e.symm_apply_apply]
  have hβ : β = gramMatrixAt g x *ᵥ c := by
    funext j
    change g.inner x (w j) v = ∑ k, gramMatrixAt g x j k * c k
    calc
      g.inner x (w j) v = g.inner x (w j) (∑ k, c k • w k) :=
        congrArg (g.inner x (w j)) hv.symm
      _ = ∑ k, c k * g.inner x (w j) (w k) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ k, gramMatrixAt g x j k * c k := by
        apply Finset.sum_congr rfl
        intro k _
        change c k * gramMatrixAt g x j k = gramMatrixAt g x j k * c k
        exact mul_comm _ _
  have hback : (gramMatrixAt g x)⁻¹ *ᵥ β = c := by
    rw [hβ, Matrix.mulVec_mulVec, gramMatrixAt_inv_mul_self, Matrix.one_mulVec]
  calc
    _ = ∑ i, g.inner x u (w i) * ((gramMatrixAt g x)⁻¹ *ᵥ β) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (gramMatrixAt g x)⁻¹ i j *
        (g.inner x u (w i) * β j) =
          g.inner x u (w i) * ((gramMatrixAt g x)⁻¹ i j * β j)
      ring
    _ = ∑ i, g.inner x u (w i) * c i := by rw [hback]
    _ = g.inner x u v := by
      calc
        _ = g.inner x u (∑ i, c i • w i) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i _
          exact mul_comm _ _
        _ = _ := congrArg (g.inner x u) hv

private theorem rankZero_derivative_pairing (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 0) (x : M) :
    tensorCovDerivPointwiseInner g 0 0 S T x =
      g.inner x (gradFun g (TensorRSField.scalar0 S.toSection) x)
        (gradFun g (TensorRSField.scalar0 T.toSection) x) := by
  unfold tensorCovDerivPointwiseInner
  simp_rw [rankZero_model_inner, rankZero_derivative_eval]
  simpa only [inner_gradFun, inner_gradFun_right] using
    inverseGram_pairing g x (gradFun g (TensorRSField.scalar0 S.toSection) x)
      (gradFun g (TensorRSField.scalar0 T.toSection) x)

variable [SigmaCompactSpace M]

/-- Use the native Borel measurable structure for actual-volume integration. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is the Borel structure by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The rank-zero native H¹ inner product is scalar L² pairing plus actual gradient energy. -/
theorem SmoothCcTensorH1.inner_eq_scalar0_energy (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensorH1 g 0 0) :
    ⟪S, T⟫_ℝ =
      (∫ x, TensorRSField.scalar0 S.toCcTensor.toSection x *
        TensorRSField.scalar0 T.toCcTensor.toSection x
        ∂riemannianVolumeMeasure I M g) +
      (∫ x, g.inner x
        (gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x)
        (gradFun g (TensorRSField.scalar0 T.toCcTensor.toSection) x)
        ∂riemannianVolumeMeasure I M g) := by
  rw [SmoothCcTensorH1.inner_def, tensorH1Inner_def,
    ← SmoothCcTensor.inner_def, SmoothCcTensor.inner_eq_integral_scalar0_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (rankZero_derivative_pairing g S.toCcTensor T.toCcTensor)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
