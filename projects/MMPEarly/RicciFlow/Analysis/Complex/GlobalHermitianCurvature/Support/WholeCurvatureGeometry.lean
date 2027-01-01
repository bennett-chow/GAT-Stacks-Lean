/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.PullbackCurvature
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.QuotientCurvature

/-! The complete six-producer curvature theorem on the original native geometry. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity

namespace HermitianCurvatureCandidates
universe uE uM uF uV uW uA uE' uN
open HermitianCurvatureGeometry
section Base
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
section RankOne
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The original compatible real model is preserved by scalar-structure equality. -/
theorem canonical_contract :
    HermitianLineCurvatureOriginal.CanonicalContract (E := E) (F := F) (V := V) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact canonical_contract_restricted
end RankOne

section Lines
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [∀ x, IsTopologicalAddGroup (A x)] [∀ x, ContinuousSMul ℂ (A x)]
  [∀ x, ContinuousConstSMul ℝ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]
omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℂ (W x)] [∀ x, ContinuousConstSMul ℝ (W x)] in
/-- Actual binary tensor geometry retains the full original real topology. -/
theorem binary_contract :
    HermitianLineCurvatureOriginal.BinaryContract (E := E) (V := V) (W := W) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact binary_contract_restricted

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- All degrees retain the original compatible real model. -/
theorem power_contract :
    HermitianLineCurvatureOriginal.PowerContract (E := E) (V := V) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact power_contract_restricted

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
/-- Positive scaling and roots retain the original compatible real model. -/
theorem scaling_root_contract :
    HermitianLineCurvatureOriginal.ScalingRootContract (E := E) (V := V) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact scaling_root_contract_restricted

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [∀ x, ContinuousConstSMul ℝ (W x)] [∀ x, IsTopologicalAddGroup (A x)]
  [∀ x, ContinuousSMul ℂ (A x)] [∀ x, ContinuousConstSMul ℝ (A x)] in
/-- The actual factor isomorphism has the produced quotient curvature. -/
theorem quotient_contract :
    HermitianLineCurvatureOriginal.QuotientContract (E := E) (V := V) (W := W) (A := A) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  exact quotient_contract_restricted

end Lines

section Pullback
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedSpace ℝ E'] [IsScalarTower ℝ ℂ E'] [FiniteDimensional ℂ E']
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E' N]
  [IsManifold 𝓘(ℂ, E') ∞ N]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E') ∞ N := HermitianCurvatureGeometry.compatibleRealIsManifold

/-- Pullback preserves both original compatible real model structures. -/
theorem pullback_contract :
    HermitianLineCurvatureOriginal.PullbackContract (E := E) (M := M) (F := F)
      (V := V) (E' := E') (N := N) := by
  have heq : NormedSpace.restrictScalars ℝ ℂ E = (inferInstance : NormedSpace ℝ E) :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  have heq' : NormedSpace.restrictScalars ℝ ℂ E' = (inferInstance : NormedSpace ℝ E') :=
    NormedSpace.restrictScalars_eq ℝ ℂ
  cases heq
  cases heq'
  exact pullback_contract_restricted
end Pullback
end Base

/-- The full six-producer family, with every original universe and topology retained. -/
theorem whole_geometric_family :
    HermitianLineCurvatureOriginal.WholeGeometricFamily.{uE,uM,uF,uV,uW,uA,uE',uN} := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ _ _ M _ _ _ F _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ _
    exact canonical_contract
  · intro E _ _ _ _ _ M _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ _
      W _ _ _ _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨binary_contract, power_contract, scaling_root_contract, quotient_contract⟩
  · intro E _ _ _ _ _ M _ _ _ F _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ _
      E' _ _ _ _ _ N _ _ _
    exact pullback_contract
end HermitianCurvatureCandidates
