import Continuation.SignatureAlternatingH1.All

/-! Consumers of the actual alternating H1 norm and its compatible L2 realization. -/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open IndexTheory.Analysis
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    ‖smoothFormToAlternatingL2 g k α‖ ≤ ‖smoothFormToAlternatingH1 g k α‖ := by
  have h := TensorH1ComplToTensorL2_norm_le g 0 k
    (smoothToTensorH1Compl g 0 k ⟨smoothFormToTensor g α⟩)
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe] at h
  exact h

example (g : SmoothRiemannianMetric I M) (k : ℕ) (u v : TensorH1Compl g 0 k) :
    ⟪tensorH1AlternatingProjection g k u, v - tensorH1AlternatingProjection g k v⟫_ℝ = 0 := by
  have hs := ContinuousLinearMap.isSymmetric_of_isIdempotentElem_of_norm_le
    (tensorH1AlternatingProjection_isStarProjection g k).isIdempotentElem
    (tensorH1AlternatingProjection_opNorm_le_one g k)
  calc
    _ = ⟪u, tensorH1AlternatingProjection g k
        (v - tensorH1AlternatingProjection g k v)⟫_ℝ := hs u _
    _ = 0 := by rw [map_sub, tensorH1AlternatingProjection_idem, sub_self, inner_zero_right]

example (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : ℕ → DifferentialForm I M k) (u : (tensorH1AlternatingProjection g k).range)
    (h : Filter.Tendsto (fun n => smoothFormToAlternatingH1 g k (α n))
      Filter.atTop (𝓝 u)) :
    Filter.Tendsto (fun n => smoothFormToAlternatingL2 g k (α n))
      Filter.atTop (𝓝 (alternatingTensorInclusion g k u)) := by
  simpa only [Function.comp_def, alternatingTensorInclusion_smoothFormToAlternatingH1] using
    ((alternatingTensorInclusion g k).continuous.tendsto u).comp h
