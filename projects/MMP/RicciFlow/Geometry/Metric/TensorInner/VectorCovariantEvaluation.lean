/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorCore
import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CovDerivPointwise

/-!
# Covariant compatibility of vector evaluation tensors

Covector evaluation intertwines the actual Levi-Civita derivative and its
induced rank-(1,0) tensor connection. The associated tensor derivative pairing
is the physical Hom-metric pairing, with coefficient one. No compactness or
positive-dimensional assumption is used.
-/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The derivative direction stays outside the covector input of the canonical
rank-(1,0) evaluation tensor. -/
theorem tensorRSCovariantDerivative_covectorEvaluationField
    (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (z : TangentSpace I x) :
    tensorRSCovariantDerivative I M 1 0 (LeviCivita g)
      (fun y => covectorEvaluationField U y) x z =
      interiorProduct (𝕜 := ℝ) (I := I) 0 x ((LeviCivita g).toFun U x z) := by
  ext α v
  obtain ⟨a, ha⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y)
    (n := (⊤ : ℕ∞)) x α
  rw [← ha]
  rw [tensorRSCovariantDerivative_apply]
  simp only [sub_apply, tensor0SCovariantDerivative_eq_multilinear,
    interior_product_apply]
  change (LeviCivita g).multilinear 0
      (fun y => interiorProduct (𝕜 := ℝ) (I := I) 0 y (U y) (a y)) x z v -
    (LeviCivita g).multilinear 1 a x z (Fin.cons (U x) v) =
      a x (Fin.cons ((LeviCivita g).toFun U x z) v)
  erw [CovariantDerivative.multilinear_apply_zero]
  have h := (LeviCivita g).multilinear_apply_succ 0
    (T := a) (Y := U) a.mdifferentiableAt U.mdifferentiableAt z v
  rw [CovariantDerivative.multilinear_apply_zero] at h
  change (LeviCivita g).multilinear 1 a x z (Fin.cons (U x) v) =
    mvfderiv (I := I) (fun y => a y (Fin.cons (U y) Fin.elim0)) x z -
      a x (Fin.cons ((LeviCivita g).toFun U x z) v) at h
  change mvfderiv (I := I) (fun y => a y (Fin.cons (U y) Fin.elim0)) x z -
    (LeviCivita g).multilinear 1 a x z (Fin.cons (U x) v) =
      a x (Fin.cons ((LeviCivita g).toFun U x z) v)
  rw [h]
  ring

omit [I.Boundaryless] [T2Space M] in
private theorem hom_inner_chartBasis (g : SmoothRiemannianMetric I M) (x : M)
    (A B : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner A B =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (gramMatrixAt g x)⁻¹ i j * g.inner x
          (A ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)))
          (B ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j))) := by
  classical
  let b := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).map
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toLinearEquiv
  let gInv : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (gramMatrixAt g x)⁻¹
  have hinv : MetricInverseInBasis g x b gInv := by
    intro i j
    constructor
    · change (∑ k, (gramMatrixAt g x)⁻¹ i k * gramMatrixAt g x k j) = _
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun Q => Q i j) (gramMatrixAt_inv_mul_self g x)
    · change (∑ k, gramMatrixAt g x i k * (gramMatrixAt g x)⁻¹ k j) = _
      have h := Matrix.mul_nonsing_inv (gramMatrixAt g x)
        ((Matrix.isUnit_iff_isUnit_det _).mp (gramMatrixAt_isUnit g x))
      simpa only [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun Q => Q i j) h
  change MetricFiberData.homFlatLinear (tangentMetricData g x).metric
    (tangentMetricData g x).metric A B = _
  convert hom_inner_eq_basis g x b gInv hinv (tangentMetricData g x).metric A B using 1
  rfl

/-- The native tensor derivative pairing is exactly the physical covariant
gradient pairing of the represented compact smooth tangent fields. -/
theorem tensorCovDerivPointwiseInner_vectorCoreToTensor
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (u v : V) (x : M) :
    tensorCovDerivPointwiseInner g 1 0
      (vectorCoreToTensor g J hJ u) (vectorCoreToTensor g J hJ v) x =
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (J u) x).toLinearMap
        ((LeviCivita g).toFun (J v) x).toLinearMap := by
  classical
  rw [tensorCovDerivPointwiseInner_def, hom_inner_chartBasis]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change tensorInnerPointwise g 1 0 x
    (TensorRSSpace.toModel (tensorRSCovariantDerivative I M 1 0 (LeviCivita g)
      (fun y => covectorEvaluationField (J u) y) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i))))
    (TensorRSSpace.toModel (tensorRSCovariantDerivative I M 1 0 (LeviCivita g)
      (fun y => covectorEvaluationField (J v) y) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j)))) = _
  rw [tensorRSCovariantDerivative_covectorEvaluationField,
    tensorRSCovariantDerivative_covectorEvaluationField,
    tensorInnerPointwise_interiorProduct_zero]
  rfl

end DifferentialGeometry.TensorMetric
end
