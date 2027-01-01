import Continuation.SignatureHodgeRealization.Realization

/-! Reading the exact native resolvent-square preimage as a twice-applied Hodge graph value. -/
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Applying the original shifted unbounded Hodge graph twice to the square-resolvent
image yields its given native L² preimage. Both intermediate domain memberships are proved. -/
theorem twoFormCurvatureShiftedResolvent_sq_graph (g : SmoothRiemannianMetric I M)
    (z : (tensorL2AlternatingProjection g 2).range) :
    let H := hodgeLaplacianTwoFormL2 g
    let R := twoFormCurvatureShiftedResolvent g
    let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    ∃ u v : H.domain, u.val = (R ^ 2) z ∧ v.val = H u + b • u.val ∧ H v + b • v.val = z := by
  let H := hodgeLaplacianTwoFormL2 g
  let R := twoFormCurvatureShiftedResolvent g
  let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let U (x : (tensorL2AlternatingProjection g 2).range) : H.domain :=
    ⟨R x, by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨x, rfl⟩⟩
  have hu (x) : H (U x) + b • (U x).val = x := by
    have h : H (U x) = x - b • (U x).val := hodgeLaplacianTwoFormL2_apply_resolvent g x
    rw [h, sub_add_cancel]
  exact ⟨U (R z), U z, rfl, (hu (R z)).symm, hu z⟩

end IndexTheory.Analysis
