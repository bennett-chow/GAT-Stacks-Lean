import Continuation.SignatureFormCalculus.All

/-! Exact top forms and reversal of the original manifold orientation. -/
noncomputable section
open DifferentialGeometry IndexTheory
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M (n + 1)) (β : DifferentialForm I M n) :
    integralTopForm g o.opposite (α + DifferentialForm.exteriorDerivative β) =
      -integralTopForm g o α := by
  rw [integralTopForm_opposite_of_compactSpace, integralTopForm_add_of_compactSpace,
    integralTopForm_exteriorDerivative_eq_zero, add_zero]
