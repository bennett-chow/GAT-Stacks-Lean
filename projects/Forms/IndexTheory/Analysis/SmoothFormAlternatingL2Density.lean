import IndexTheory.Analysis.SmoothFormAlternatingL2

/-! # Smooth forms are dense in the actual alternating L² range -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- Every element of the canonical alternating L² range is a limit of actual smooth forms. -/
theorem smoothFormToAlternatingL2_denseRange (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DenseRange (smoothFormToAlternatingL2 g k) := by
  have hs : Function.Surjective (tensorL2AlternatingProjection g k).rangeRestrict :=
    LinearMap.surjective_rangeRestrict _
  have hd := hs.denseRange.comp
    (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 0 k))
    (tensorL2AlternatingProjection g k).rangeRestrict.continuous
  apply hd.mono
  rintro _ ⟨S, rfl⟩
  refine ⟨smoothTensorAlternatingForm g S, Subtype.ext ?_⟩
  change (smoothFormToTensor g (smoothTensorAlternatingForm g S) : TensorL2 0 k g) =
    tensorL2AlternatingProjection g k (S : TensorL2 0 k g)
  rw [tensorL2AlternatingProjection_coe, smoothFormToTensor_smoothTensorAlternatingForm]

end IndexTheory.Analysis
