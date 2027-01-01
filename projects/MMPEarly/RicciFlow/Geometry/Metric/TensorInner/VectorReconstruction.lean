/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorCore
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Native reconstruction of rank-(1,0) tensors

Finite-dimensional fibre duality identifies the actual covector-evaluation
tensor with its tangent vector. The induced inverse is smooth as a bundle map;
compact support is preserved without a compact-manifold assumption.
-/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def vectorEvaluationAt (x : M) :
    TangentSpace I x →L[ℝ] TensorRSSpace 1 0 I x :=
  LinearMap.toContinuousLinearMap
    { toFun := interiorProduct (𝕜 := ℝ) (I := I) 0 x
      map_add' v w := by
        ext α z
        exact congrArg (fun f => f z) (α.curryLeft.map_add v w)
      map_smul' c v := by
        ext α z
        exact congrArg (fun f => f z) (α.curryLeft.map_smul c v) }

private def covectorDualEquiv (x : M) :
    Tensor0SSpace 1 I x ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).toLinearEquiv |>.trans
    (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).toLinearEquiv |>.trans
    LinearMap.toContinuousLinearMap.symm

private def scalarTensorEquiv (x : M) : Tensor0SSpace 0 I x ≃ₗ[ℝ] ℝ :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).toLinearEquiv |>.trans
    (continuousMultilinearCurryFin0 ℝ (TangentSpace I x) ℝ).toLinearEquiv

private theorem vectorEvaluationAt_bijective (x : M) :
    Function.Bijective (vectorEvaluationAt (I := I) x) := by
  constructor
  · intro v w h
    apply (Module.evalEquiv ℝ (TangentSpace I x)).injective
    ext α
    have he := congrArg (fun T : TensorRSSpace 1 0 I x =>
      scalarTensorEquiv x (T ((covectorDualEquiv x).symm α))) h
    exact he
  · intro T
    let d : Module.Dual ℝ (Module.Dual ℝ (TangentSpace I x)) :=
      (scalarTensorEquiv x).toLinearMap.comp
        (T.toLinearMap.comp (covectorDualEquiv x).symm.toLinearMap)
    let v := (Module.evalEquiv ℝ (TangentSpace I x)).symm d
    refine ⟨v, ?_⟩
    ext α z
    have h := Module.apply_evalEquiv_symm_apply ℝ (TangentSpace I x)
      (covectorDualEquiv x α) d
    change α (Fin.snoc 0 v) = (T ((covectorDualEquiv x).symm (covectorDualEquiv x α))) 0 at h
    rw [LinearEquiv.symm_apply_apply] at h
    change α (Fin.cons v z) = (T α) z
    convert h using 1
    · congr 1
      ext i
      fin_cases i
      rfl
    · congr 1
      exact Subsingleton.elim _ _

/-- The canonical continuous linear equivalence between tangent vectors and
actual rank-(1,0) covector-evaluation tensors, including in dimension zero. -/
def vectorEvaluationEquiv (x : M) : TangentSpace I x ≃L[ℝ] TensorRSSpace 1 0 I x :=
  (LinearEquiv.ofBijective (vectorEvaluationAt (I := I) x).toLinearMap
    (vectorEvaluationAt_bijective x)).toContinuousLinearEquiv

/-- The forward fibre equivalence is the established canonical interior product. -/
@[simp] theorem vectorEvaluationEquiv_apply (x : M) (v : TangentSpace I x) :
    vectorEvaluationEquiv x v = interiorProduct (𝕜 := ℝ) (I := I) 0 x v := rfl

/-- Recover the actual tangent vector represented by a rank-(1,0) tensor. -/
def vectorReconstructionAt (x : M) : TensorRSSpace 1 0 I x →L[ℝ] TangentSpace I x :=
  (vectorEvaluationEquiv (I := I) x).symm.toContinuousLinearMap

/-- Reconstruction followed by evaluation returns every actual fibre tensor. -/
@[simp] theorem interiorProduct_vectorReconstructionAt (x : M)
    (T : TensorRSSpace 1 0 I x) :
    interiorProduct (𝕜 := ℝ) (I := I) 0 x (vectorReconstructionAt x T) = T :=
  (vectorEvaluationEquiv x).apply_symm_apply T

/-- Evaluation followed by reconstruction returns the original tangent vector. -/
@[simp] theorem vectorReconstructionAt_interiorProduct (x : M) (v : TangentSpace I x) :
    vectorReconstructionAt x (interiorProduct (𝕜 := ℝ) (I := I) 0 x v) = v :=
  (vectorEvaluationEquiv x).symm_apply_apply v

variable [T2Space M]

private theorem vectorEvaluation_contMDiff :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel 1 0 ℝ E)) ∞
      (fun x : M => (⟨x, (vectorEvaluationEquiv (I := I) x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel 1 0 ℝ E)
          (fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace 1 0 I y))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
  intro U
  exact (covectorEvaluationField U).contMDiff

/-- The genuine fibre inverse sends every smooth native rank-(1,0) tensor field
to a smooth tangent section. -/
theorem contMDiff_vectorReconstruction
    (S : TensorRSField (𝕜 := ℝ) (I := I) (M := M) ∞ 1 0) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, vectorReconstructionAt x (S x)⟩ : TotalSpace E (TangentSpace I))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi := (vectorEvaluation_contMDiff (I := I) (M := M)).clm_bundle_inverse
    (fun _ => ContinuousLinearMap.isInvertible_equiv)
  simp only [ContinuousLinearMap.inverse_equiv] at hi
  exact hi.clm_bundle_apply S.contMDiff

end DifferentialGeometry.TensorMetric

namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The compact tangent subtype has actual compact support. -/
theorem compactlySupportedSmoothTangentSections_support
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    HasCompactSupport (U.val : ∀ x, TangentSpace I x) := U.property

/-- Linear reconstruction of every native compact rank-(1,0) tensor as a smooth
tangent section. -/
def reconstructVectorField (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 1 0 →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun S := ⟨fun x => vectorReconstructionAt x (S.toSection x),
    contMDiff_vectorReconstruction S.toSection⟩
  map_add' S T := by
    apply ContMDiffSection.ext
    intro x
    exact (vectorReconstructionAt x).map_add _ _
  map_smul' c S := by
    apply ContMDiffSection.ext
    intro x
    exact (vectorReconstructionAt x).map_smul c _

/-- The reconstructed smooth section uses the canonical fibre inverse at every point. -/
@[simp] theorem reconstructVectorField_apply (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) (x : M) :
    reconstructVectorField g S x = vectorReconstructionAt x (S.toSection x) := rfl

/-- Reconstruction preserves compact support of every native compact tensor. -/
theorem hasCompactSupport_reconstructVectorField (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    HasCompactSupport (reconstructVectorField g S : ∀ x, TangentSpace I x) := by
  apply HasCompactSupport.intro S.hasCompactSupport
  intro x hx
  have hz : S.toSection x = 0 := by
    apply (tensorRSSpaceContinuousLinearEquiv (I := I) 1 0 x).injective
    rw [map_zero]
    change TensorRSSpace.toModel (S.toSection x) = 0
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => TensorRSSpace.toModel (S.toSection y)) hx
  change vectorReconstructionAt x (S.toSection x) = 0
  rw [hz, map_zero]

/-- Reconstruction is the inverse of the established representation on every
compact smooth tangent core. -/
theorem reconstructVectorField_vectorCoreToTensor
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) (v : V) :
    reconstructVectorField g (vectorCoreToTensor g J hJ v) = J v := by
  apply ContMDiffSection.ext
  intro x
  exact vectorReconstructionAt_interiorProduct x (J v x)

/-- Evaluation of the reconstructed field returns the original arbitrary tensor. -/
theorem vectorCoreToTensor_reconstructVectorField (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    vectorCoreToTensor g (reconstructVectorField g)
      (hasCompactSupport_reconstructVectorField g) S = S := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  exact interiorProduct_vectorReconstructionAt x (S.toSection x)

/-- The natural linear equivalence of all compact smooth tangent sections with
all native compact rank-(1,0) tensors. -/
def compactTangentTensorEquiv (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothTangentSections (I := I) (M := M) ≃ₗ[ℝ]
      SmoothCcTensor g 1 0 where
  toFun := vectorCoreToTensor g ((compactlySupportedSmoothTangentSections I M).subtype)
    compactlySupportedSmoothTangentSections_support
  invFun S := ⟨reconstructVectorField g S, hasCompactSupport_reconstructVectorField g S⟩
  left_inv U := by
    apply Subtype.ext
    exact reconstructVectorField_vectorCoreToTensor g _ _ U
  right_inv S := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact interiorProduct_vectorReconstructionAt x (S.toSection x)
  map_add' U W := (vectorCoreToTensor g _ _).map_add U W
  map_smul' c U := (vectorCoreToTensor g _ _).map_smul c U

/-- The forward compact equivalence is exactly the established vector-core map. -/
@[simp] theorem compactTangentTensorEquiv_apply (g : SmoothRiemannianMetric I M)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    compactTangentTensorEquiv g U = vectorCoreToTensor g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support U := rfl

/-- The inverse compact equivalence recovers the canonical reconstructed section. -/
@[simp] theorem compactTangentTensorEquiv_symm_apply (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    ((compactTangentTensorEquiv g).symm S).val = reconstructVectorField g S := rfl

end DifferentialGeometry.Integral.L2
end
