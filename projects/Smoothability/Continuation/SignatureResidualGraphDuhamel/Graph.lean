import Continuation.SignatureHodgeSpectrum.Heat

/-! Original shifted resolvent graph powers on smooth forms and their heat action. -/
noncomputable section
open DifferentialGeometry Manifold
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The original smooth shifted Hodge square gives the exact preimage of its form under
the square of the actual compact curvature-shifted resolvent. -/
theorem twoFormCurvatureShiftedResolvent_sq_smooth_shifted_sq (α : DifferentialForm I M 2) :
    let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    let B := metricHodgeLaplacianTwoForm g o + c • LinearMap.id
    (twoFormCurvatureShiftedResolvent g ^ 2) (smoothFormToAlternatingL2 g 2 ((B ^ 2) α)) =
      smoothFormToAlternatingL2 g 2 α := by
  let j := smoothFormToAlternatingL2 g 2
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let B := metricHodgeLaplacianTwoForm g o + c • LinearMap.id
  let R := twoFormCurvatureShiftedResolvent g
  have h (β : DifferentialForm I M 2) : R (j (B β)) = j β :=
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o β
  change R (R (j (B (B α)))) = j α
  rw [h, h]

/-- Heat and the actual shifted resolvent commute on every native alternating L² input. -/
theorem twoFormHeatSemigroup_commute_shiftedResolvent {t : ℝ} (ht : 0 ≤ t) :
    Commute (twoFormHeatSemigroup g o t) (twoFormCurvatureShiftedResolvent g) := by
  ext1 f
  apply (twoFormCurvatureShiftedResolventEigenbasis g).repr.injective
  ext i
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let S := twoFormHeatSemigroup g o t
  let R := twoFormCurvatureShiftedResolvent g
  let μ : ℝ := i.1
  let h := Real.exp (-(μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  have hs (v) : b.repr (S v) i = h * b.repr v i :=
    twoFormHeatSemigroup_repr_apply g o ht v i
  have hr (v) : b.repr (R v) i = μ * b.repr v i :=
    twoFormCurvatureShiftedResolvent_repr_apply g v i
  change b.repr (S (R f)) i = b.repr (R (S f)) i
  calc
    _ = h * (μ * b.repr f i) := (hs (R f)).trans (congrArg (h * ·) (hr f))
    _ = μ * (h * b.repr f i) := mul_left_comm _ _ _
    _ = _ := ((hr (S f)).trans (congrArg (μ * ·) (hs f))).symm

end IndexTheory.Analysis
