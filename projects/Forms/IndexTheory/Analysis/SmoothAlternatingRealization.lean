import IndexTheory.Analysis.SmoothFormL2Pairing

/-! # Smooth realization in the alternating completion in every degree -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- Alternating a smooth tensor representative realizes the original alternating
L² vector, in arbitrary degree and without a positive-dimension hypothesis. -/
theorem smoothTensorAlternatingForm_realizes
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : (tensorL2AlternatingProjection g k).range) (T : SmoothCcTensor g 0 k)
    (hT : (T : TensorL2 0 k g) = (u : TensorL2 0 k g)) :
    smoothFormToAlternatingL2 g k (smoothTensorAlternatingForm g T) = u := by
  apply Subtype.ext
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g k v

/-- A smooth tensor representative of an alternating L² vector gives its unique
smooth differential-form representative. -/
theorem existsUnique_smoothForm_of_tensor_realization
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : (tensorL2AlternatingProjection g k).range) (T : SmoothCcTensor g 0 k)
    (hT : (T : TensorL2 0 k g) = (u : TensorL2 0 k g)) :
    ∃! α : DifferentialForm I M k, smoothFormToAlternatingL2 g k α = u := by
  refine ⟨smoothTensorAlternatingForm g T, smoothTensorAlternatingForm_realizes g k u T hT, ?_⟩
  intro α hα
  exact smoothFormToAlternatingL2_injective g k
    (hα.trans (smoothTensorAlternatingForm_realizes g k u T hT).symm)

end IndexTheory.Analysis
