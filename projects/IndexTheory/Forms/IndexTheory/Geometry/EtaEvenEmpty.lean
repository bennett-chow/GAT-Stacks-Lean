import IndexTheory.Geometry.EtaEvenReal

/-! # Vanishing of the eta invariant on an empty manifold -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] [IsEmpty M]

/-- The even eta invariant of the empty oriented three-manifold is zero. -/
theorem etaEvenReal_eq_zero_of_isEmpty (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) : etaEvenReal g o = 0 := by
  have ho : o.opposite = o := ManifoldOrientation.ext (fun x => isEmptyElim x)
  have he := etaEven_opposite g o
  rw [ho] at he
  have hre := congrArg Complex.re he
  change etaEvenReal g o = -etaEvenReal g o at hre
  linarith
end IndexTheory
