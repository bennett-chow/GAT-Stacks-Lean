import IndexTheory.Analysis.AlternatingSobolevProjection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-! # Inclusion of alternating tensor Sobolev ranges

The map is the actual tensor H¹-to-L² inclusion restricted to the ranges of
normalized antisymmetrization. The ranges are complete, and smooth tensors
supply density of the inclusion.
-/
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) (k : ℕ)

private theorem alternatingInclusion_mapsTo :
    ∀ x ∈ (tensorH1AlternatingProjection g k).range,
      TensorH1ComplToTensorL2 g 0 k x ∈ (tensorL2AlternatingProjection g k).range := by
  rintro _ ⟨x, rfl⟩
  refine ⟨TensorH1ComplToTensorL2 g 0 k x, ?_⟩
  exact (congrArg (fun T : TensorH1Compl g 0 k →L[ℝ] TensorL2 0 k g => T x)
    (tensorAlternatingProjection_inclusion g k)).symm

/-- The canonical inclusion between the alternating H¹ and L² tensor ranges. -/
def alternatingTensorInclusion :
    (tensorH1AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range :=
  (TensorH1ComplToTensorL2 g 0 k).restrict (alternatingInclusion_mapsTo g k)

@[simp] theorem alternatingTensorInclusion_coe
    (u : (tensorH1AlternatingProjection g k).range) :
    (alternatingTensorInclusion g k u : TensorL2 0 k g) =
      TensorH1ComplToTensorL2 g 0 k (u : TensorH1Compl g 0 k) := rfl

/-- Restriction preserves the canonical inclusion diagram. -/
theorem alternatingTensorInclusion_subtypeL :
    (tensorL2AlternatingProjection g k).range.subtypeL.comp
        (alternatingTensorInclusion g k) =
      (TensorH1ComplToTensorL2 g 0 k).comp
        (tensorH1AlternatingProjection g k).range.subtypeL := by
  ext u
  rfl

/-- The alternating L² tensor range is complete. -/
instance alternatingTensorL2_completeSpace :
    CompleteSpace (tensorL2AlternatingProjection g k).range :=
  (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (tensorL2AlternatingProjection_isStarProjection g k).isIdempotentElem).isComplete.completeSpace_coe

/-- The alternating H¹ tensor range is complete. -/
instance alternatingTensorH1_completeSpace :
    CompleteSpace (tensorH1AlternatingProjection g k).range :=
  (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (tensorH1AlternatingProjection_isStarProjection g k).isIdempotentElem).isComplete.completeSpace_coe

/-- Smooth tensors imply that the canonical alternating inclusion has dense range. -/
theorem alternatingTensorInclusion_denseRange : DenseRange (alternatingTensorInclusion g k) := by
  have hf : DenseRange (TensorH1ComplToTensorL2 g 0 k) := by
    apply (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 0 k)).mono
    rintro _ ⟨S, rfl⟩
    refine ⟨smoothToTensorH1Compl g 0 k ⟨S⟩, ?_⟩
    exact TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 k ⟨S⟩
  have hs : Function.Surjective (tensorL2AlternatingProjection g k).rangeRestrict :=
    LinearMap.surjective_rangeRestrict _
  have hd := hs.denseRange.comp hf (tensorL2AlternatingProjection g k).rangeRestrict.continuous
  have heq : (tensorL2AlternatingProjection g k).rangeRestrict ∘
      TensorH1ComplToTensorL2 g 0 k =
      alternatingTensorInclusion g k ∘ (tensorH1AlternatingProjection g k).rangeRestrict := by
    funext x
    apply Subtype.ext
    exact (congrArg (fun T : TensorH1Compl g 0 k →L[ℝ] TensorL2 0 k g => T x)
      (tensorAlternatingProjection_inclusion g k)).symm
  rw [heq] at hd
  exact hd.of_comp

end IndexTheory.Analysis
