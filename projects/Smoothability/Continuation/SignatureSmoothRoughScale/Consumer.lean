import Continuation.SignatureSmoothRoughScale.All

/-! Each smooth forcing term has a native representative at every prescribed positive order. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (k : ℕ) (S : SmoothCcTensor g 0 k)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃! T : TensorHs g 0 k σ, tensorHsToL2 (tensorResolventL2_covariant_isCompactOperator g k)
        hσ T = SmoothCcTensor.toL2 S := by
  refine ⟨smoothCovariantTensorHs g k σ S, smoothCovariantTensorHs_toL2 g k hσ S, ?_⟩
  intro y hy
  exact tensorHsToL2_injective hσ (hy.trans (smoothCovariantTensorHs_toL2 g k hσ S).symm)
