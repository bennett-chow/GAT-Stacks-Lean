import Continuation.SignatureRoughCompactness.All

/-! Bounded sequences of ambient ordered tensors, including nonsymmetric two-tensors. -/
noncomputable section
open Filter Set DifferentialGeometry IndexTheory.Analysis
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (k : ℕ) (f : ℕ → TensorL2 0 k g)
    (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ u : TensorL2 0 k g, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => tensorResolventL2 g 0 k (f (φ n))) atTop (𝓝 u) := by
  obtain ⟨K, hK, hsub⟩ :=
    (tensorResolventL2_covariant_isCompactOperator g k).image_closedBall_subset_compact 1
  have hh (n : ℕ) : tensorResolventL2 g 0 k (f n) ∈ K :=
    hsub ⟨f n, by simpa only [Metric.mem_closedBall, dist_zero_right] using hf n, rfl⟩
  obtain ⟨u, _, φ, hφ, ht⟩ := hK.tendsto_subseq hh
  exact ⟨u, φ, hφ, ht⟩
