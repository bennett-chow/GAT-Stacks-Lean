/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.TensorInner.VectorReconstruction
import RicciFlow.Analysis.Sobolev.VectorH1Core

/-!
# Density of actual compact smooth tangent fields

The native reconstruction equivalence supplies all compact rank-(1,0) tensors.
Their existing L² and H¹ completion density therefore applies to the actual
vector lifts. No countable trial family or convergence premise is used.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The physical cross mass density of arbitrary reconstructed compact tensors
is integrable against the actual Riemannian volume. -/
theorem integrable_reconstructVectorField (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 1 0) :
    Integrable (fun x => g.inner x (reconstructVectorField g S x)
      (reconstructVectorField g T x)) (riemannianVolumeMeasure I M g) :=
  integrable_vectorCore_mass g (reconstructVectorField g)
    (hasCompactSupport_reconstructVectorField g) S T

/-- The L² pairing of arbitrary native rank-(1,0) tensors is the physical mass
pairing of their actual reconstructed compact smooth tangent fields. -/
theorem inner_reconstructVectorField (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 1 0) :
    ⟪(S : TensorL2 1 0 g), (T : TensorL2 1 0 g)⟫_ℝ =
      ∫ x, g.inner x (reconstructVectorField g S x) (reconstructVectorField g T x)
        ∂riemannianVolumeMeasure I M g := by
  have h := inner_vectorCoreToTensor g (reconstructVectorField g)
    (hasCompactSupport_reconstructVectorField g) S T
  simpa only [vectorCoreToTensor_reconstructVectorField] using h

/-- The actual completed L² norm is the physical mass norm of reconstruction. -/
theorem norm_sq_reconstructVectorField (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 1 0) :
    ‖(S : TensorL2 1 0 g)‖ ^ 2 =
      ∫ x, g.inner x (reconstructVectorField g S x) (reconstructVectorField g S x)
        ∂riemannianVolumeMeasure I M g := by
  rw [← real_inner_self_eq_norm_sq, inner_reconstructVectorField]

/-- Actual compact smooth tangent fields have dense canonical image in the
existing tensor L² completion. -/
theorem denseRange_compactTangentTensorL2 (g : SmoothRiemannianMetric I M) :
    DenseRange (fun U : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
      (compactTangentTensorEquiv g U : TensorL2 1 0 g)) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 1 0)).mono
  rintro z ⟨S, rfl⟩
  refine ⟨(compactTangentTensorEquiv g).symm S, ?_⟩
  exact congrArg (fun T : SmoothCcTensor g 1 0 => (T : TensorL2 1 0 g))
    ((compactTangentTensorEquiv g).apply_symm_apply S)

variable [I.Boundaryless]

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The canonical tangent H¹ lift supplies every existing compact tensor H¹
core element, without a positive-dimensional assumption. -/
theorem vectorCoreToTensorH1_compactTangent_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support) := by
  intro S
  refine ⟨(compactTangentTensorEquiv g).symm S.toCcTensor, ?_⟩
  apply SmoothCcTensorH1.ext
  change compactTangentTensorEquiv g ((compactTangentTensorEquiv g).symm S.toCcTensor) = _
  exact (compactTangentTensorEquiv g).apply_symm_apply S.toCcTensor

/-- Actual compact smooth tangent fields have dense canonical image in the
existing intrinsic tensor H¹ completion. -/
theorem denseRange_compactTangentTensorH1 (g : SmoothRiemannianMetric I M) :
    DenseRange (fun U : compactlySupportedSmoothTangentSections (I := I) (M := M) =>
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
        (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support U)) := by
  apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensorH1 g 1 0)).mono
  rintro z ⟨S, rfl⟩
  obtain ⟨U, hU⟩ := vectorCoreToTensorH1_compactTangent_surjective g S
  refine ⟨U, ?_⟩
  exact congrArg (smoothToTensorH1Compl g 1 0) hU

end DifferentialGeometry.Integral.L2
end
