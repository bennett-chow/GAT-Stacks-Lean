/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Scalar

/-! The standard H1 closure of compact smooth scalar tests in a manifold domain. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Scalar compact smooth tests whose closed support lies in the given domain,
inside the existing canonical tensor H1 test space. -/
def smoothScalarTestsOn (g : SmoothRiemannianMetric I M) (U : Set M) :
    Submodule ℝ (SmoothCcTensorH1 g 0 0) where
  carrier := {S | tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U}
  zero_mem' := by
    simp [SmoothCcTensorH1.toCcTensor_zero, SmoothCcTensor.toSection_zero,
      TensorRSField.scalar0_zero]
  add_mem' := by
    intro S T hS hT
    have hadd : TensorRSField.scalar0 (S + T).toCcTensor.toSection =
        TensorRSField.scalar0 S.toCcTensor.toSection +
          TensorRSField.scalar0 T.toCcTensor.toSection := by
      rw [SmoothCcTensorH1.toCcTensor_add, SmoothCcTensor.toSection_add,
        TensorRSField.scalar0_add]
    change tsupport (TensorRSField.scalar0 (S + T).toCcTensor.toSection) ⊆ U
    rw [hadd]
    exact (tsupport_add _ _).trans (union_subset hS hT)
  smul_mem' := by
    intro c S hS
    have hsm : TensorRSField.scalar0 (c • S).toCcTensor.toSection =
        c • TensorRSField.scalar0 S.toCcTensor.toSection := by
      rw [SmoothCcTensorH1.toCcTensor_smul, SmoothCcTensor.toSection_smul,
        TensorRSField.scalar0_smul]
    change tsupport (TensorRSField.scalar0 (c • S).toCcTensor.toSection) ⊆ U
    rw [hsm]
    exact (tsupport_smul_subset_right (fun _ : M => c)
      (TensorRSField.scalar0 S.toCcTensor.toSection)).trans hS

/-- The usual H1_0 domain space, realized as a closed submodule of the existing
scalar tensor H1 completion. This definition is by compact-test closure and
does not assert a boundary trace theorem for irregular domains. -/
def scalarH10 (g : SmoothRiemannianMetric I M) (U : Set M) :
    Submodule ℝ (TensorH1Compl g 0 0) :=
  ((smoothScalarTestsOn g U).map
    (smoothToTensorH1Compl g 0 0).toLinearMap).topologicalClosure

instance scalarH10_complete (g : SmoothRiemannianMetric I M) (U : Set M) :
    CompleteSpace (scalarH10 g U) :=
  ((smoothScalarTestsOn g U).map
    (smoothToTensorH1Compl g 0 0).toLinearMap).isClosed_topologicalClosure.completeSpace_coe

/-- Every actual compact smooth test in the domain belongs to its H1_0 closure. -/
theorem smooth_mem_scalarH10 (g : SmoothRiemannianMetric I M) {U : Set M}
    {S : SmoothCcTensorH1 g 0 0}
    (hS : tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U) :
    smoothToTensorH1Compl g 0 0 S ∈ scalarH10 g U :=
  Submodule.le_topologicalClosure _ ⟨S, hS, rfl⟩

/-- Enlarging the domain enlarges the standard compact-test H1 closure. -/
theorem scalarH10_mono (g : SmoothRiemannianMetric I M) {U V : Set M}
    (hUV : U ⊆ V) : scalarH10 g U ≤ scalarH10 g V := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.map_mono
  intro S hS
  exact hS.trans hUV
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
