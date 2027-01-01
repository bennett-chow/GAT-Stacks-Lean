import Continuation.SignatureHodgeRoughDomain.All

/-! Membership in the domain is tested by solvability of the original ambient rough equation. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

example (g : SmoothRiemannianMetric I M) (u : (tensorL2AlternatingProjection g 2).range) :
    u ∈ (hodgeLaplacianTwoFormL2 g).domain ↔
      ∃ z : TensorL2 0 2 g, tensorResolventL2 g 0 2 z = u.val := by
  rw [hodgeLaplacianTwoFormL2_domain_eq_roughResolventRange]
  rfl
