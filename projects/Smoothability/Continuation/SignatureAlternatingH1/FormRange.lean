import Continuation.SignatureAlternatingH1.Inclusion

/-! Actual smooth forms in the original alternating H1 range. -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

private def smoothFormH1Linear (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] SmoothCcTensorH1 g 0 k where
  toFun α := ⟨smoothFormToTensor g α⟩
  map_add' α β := SmoothCcTensorH1.ext ((smoothFormToTensor g).map_add α β)
  map_smul' c α := SmoothCcTensorH1.ext ((smoothFormToTensor g).map_smul c α)

/-- The canonical smooth-form map into the actual alternating H1 projection range. -/
def smoothFormToAlternatingH1 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] (tensorH1AlternatingProjection g k).range :=
  ((smoothToTensorH1Compl g 0 k).toLinearMap.comp (smoothFormH1Linear g k)).codRestrict _
    (fun α => by
      refine ⟨smoothToTensorH1Compl g 0 k (smoothFormH1Linear g k α), ?_⟩
      change tensorH1AlternatingProjection g k
          ((smoothFormH1Linear g k α : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k) = _
      rw [tensorH1AlternatingProjection_coe]
      apply congrArg (fun S : SmoothCcTensorH1 g 0 k => (S : TensorH1Compl g 0 k))
      apply SmoothCcTensorH1.ext
      exact (smoothAlternatingH1Projection_toCcTensor g k _).trans
        (smoothAlternatingProjection_smoothFormToTensor g k α))

@[simp] theorem smoothFormToAlternatingH1_coe (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    (smoothFormToAlternatingH1 g k α : TensorH1Compl g 0 k) =
      ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 k) : TensorH1Compl g 0 k) := rfl

/-- The range-restricted original H1-to-L2 map takes each smooth form to its actual L2 image. -/
@[simp] theorem alternatingTensorInclusion_smoothFormToAlternatingH1
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    alternatingTensorInclusion g k (smoothFormToAlternatingH1 g k α) =
      smoothFormToAlternatingL2 g k α := by
  apply Subtype.ext
  change TensorH1ComplToTensorL2 g 0 k
      (smoothToTensorH1Compl g 0 k ⟨smoothFormToTensor g α⟩) = _
  exact TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 k _

/-- No nonzero smooth form is lost in the actual alternating H1 completion. -/
theorem smoothFormToAlternatingH1_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (smoothFormToAlternatingH1 g k) := by
  intro α β h
  apply smoothFormToAlternatingL2_injective g k
  simpa only [alternatingTensorInclusion_smoothFormToAlternatingH1] using
    congrArg (alternatingTensorInclusion g k) h

/-- Smooth forms are dense for the original alternating H1 norm, in every degree. -/
theorem smoothFormToAlternatingH1_denseRange (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (smoothFormToAlternatingH1 g k) := by
  have hs : Function.Surjective (tensorH1AlternatingProjection g k).rangeRestrict :=
    LinearMap.surjective_rangeRestrict _
  have hd := hs.denseRange.comp
    (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensorH1 g 0 k))
    (tensorH1AlternatingProjection g k).rangeRestrict.continuous
  apply hd.mono
  rintro _ ⟨S, rfl⟩
  refine ⟨smoothTensorAlternatingForm g S.toCcTensor, ?_⟩
  apply Subtype.ext
  rw [smoothFormToAlternatingH1_coe]
  change _ = tensorH1AlternatingProjection g k (S : TensorH1Compl g 0 k)
  rw [tensorH1AlternatingProjection_coe]
  apply congrArg (fun T : SmoothCcTensorH1 g 0 k => (T : TensorH1Compl g 0 k))
  apply SmoothCcTensorH1.ext
  rw [smoothAlternatingH1Projection_toCcTensor]
  exact smoothFormToTensor_smoothTensorAlternatingForm g k S.toCcTensor

/-- Range restriction preserves exactly the original H1 energy norm. -/
theorem norm_smoothFormToAlternatingH1 (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    ‖smoothFormToAlternatingH1 g k α‖ = ‖(⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 k)‖ :=
  UniformSpace.Completion.norm_coe _

end IndexTheory.Analysis
