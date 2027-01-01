import Continuation.SignatureCompactResolvent.All

/-! Unit-bounded forcing has a subsequence converging after applying the actual resolvent. -/
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry IndexTheory.Analysis
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (f : ℕ → (tensorL2AlternatingProjection g 2).range)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ u : (tensorL2AlternatingProjection g 2).range, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => twoFormCurvatureShiftedResolvent g (f (φ n))) atTop (𝓝 u) := by
  obtain ⟨K, hK, hsub⟩ :=
    (twoFormCurvatureShiftedResolvent_isCompactOperator g).image_closedBall_subset_compact 1
  have hh (n : ℕ) : twoFormCurvatureShiftedResolvent g (f n) ∈ K :=
    hsub ⟨f n, by simpa only [Metric.mem_closedBall, dist_zero_right] using hf n, rfl⟩
  obtain ⟨u, _, φ, hφ, ht⟩ := hK.tendsto_subseq hh
  exact ⟨u, φ, hφ, ht⟩
