import Continuation.SignatureAlternatingL2.Projection
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Continuation.SignatureTensorL2.DenseEmbedding

/-! # Smooth forms in the actual alternating L² space -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The canonical smooth-form map into the actual alternating tensor L² range. -/
def smoothFormToAlternatingL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] (tensorL2AlternatingProjection g k).range :=
  (((SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap).comp
    (smoothFormToTensor g)).codRestrict _ (fun α => by
      refine ⟨(smoothFormToTensor g α : TensorL2 0 k g), ?_⟩
      simp only [tensorL2AlternatingProjection_coe, smoothAlternatingProjection_smoothFormToTensor,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SmoothCcTensor.toL2_apply])

/-- The range-valued map has precisely the existing tensor L² realization. -/
@[simp] theorem smoothFormToAlternatingL2_coe
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    (smoothFormToAlternatingL2 g k α : TensorL2 0 k g) =
      (smoothFormToTensor g α : TensorL2 0 k g) := rfl

/-- The actual projection range is a complete subspace of the original completion. -/
instance alternatingTensorL2_completeSpace (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CompleteSpace (tensorL2AlternatingProjection g k).range := by
  have hc := ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (tensorL2AlternatingProjection_isStarProjection g k).isIdempotentElem
  exact hc.isComplete.completeSpace_coe

/-- No nonzero smooth form is lost in its actual alternating L² realization. -/
theorem smoothFormToAlternatingL2_injective
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (smoothFormToAlternatingL2 g k) := by
  intro α β h
  have he : smoothFormToTensor g α = smoothFormToTensor g β :=
    SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq _ _
      (congrArg (fun u : (tensorL2AlternatingProjection g k).range =>
        (u : TensorL2 0 k g)) h)
  simpa only [smoothTensorAlternatingForm_smoothFormToTensor] using
    congrArg (smoothTensorAlternatingForm g) he

/-- Smooth forms are dense in the actual alternating range, in every degree. -/
theorem smoothFormToAlternatingL2_denseRange
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (smoothFormToAlternatingL2 g k) := by
  have hs : Function.Surjective (tensorL2AlternatingProjection g k).rangeRestrict :=
    LinearMap.surjective_rangeRestrict _
  have hd := hs.denseRange.comp
    (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 0 k))
    (tensorL2AlternatingProjection g k).rangeRestrict.continuous
  apply hd.mono
  rintro _ ⟨S, rfl⟩
  refine ⟨smoothTensorAlternatingForm g S, ?_⟩
  apply Subtype.ext
  change (smoothFormToTensor g (smoothTensorAlternatingForm g S) : TensorL2 0 k g) =
    tensorL2AlternatingProjection g k (S : TensorL2 0 k g)
  rw [smoothFormToTensor_smoothTensorAlternatingForm, tensorL2AlternatingProjection_coe]

/-- The range inclusion preserves exactly the original tensor norm. -/
theorem norm_smoothFormToAlternatingL2 (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    ‖smoothFormToAlternatingL2 g k α‖ = ‖(smoothFormToTensor g α : TensorL2 0 k g)‖ := rfl

end IndexTheory.Analysis
