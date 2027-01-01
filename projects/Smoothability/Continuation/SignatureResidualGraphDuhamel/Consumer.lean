import Continuation.SignatureResidualGraphDuhamel.All

/-! The native graph correction for a constant smooth trajectory over a unit-length interval. -/
noncomputable section
open Set MeasureTheory DifferentialGeometry IndexTheory IndexTheory.Analysis
open scoped Manifold ContDiff Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    let j := smoothFormToAlternatingL2 g 2
    let S := twoFormHeatSemigroup g o
    let Δ := metricHodgeLaplacianTwoForm g o
    let B := Δ + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • LinearMap.id
    ∃ z : (tensorL2AlternatingProjection g 2).range,
      (twoFormCurvatureShiftedResolvent g ^ 2) z = S 1 (j α) - j α ∧
      (twoFormCurvatureShiftedResolvent g ^ 2) z = -(∫ s in (1 : ℝ)..2, S (2 - s) (j (Δ α))) ∧
      ‖z‖ ≤ ‖j ((B ^ 2) (Δ α))‖ := by
  let Δ := metricHodgeLaplacianTwoForm g o
  let j := smoothFormToAlternatingL2 g 2
  let B := Δ + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • LinearMap.id
  let A := ‖j ((B ^ 2) (Δ α))‖
  have h := twoFormHeatSemigroup_sub_smoothTrajectory_eq_integral_from g o
    (fun _ => α) (fun _ => Δ α) (ε := 1) (t := 2) zero_lt_one (by norm_num)
    continuousOn_const (fun s _ => by
      change HasDerivAt (fun _ : ℝ => j α) (j (Δ α) - j (Δ α)) s
      rw [sub_self]
      exact hasDerivAt_const s (j α))
  obtain ⟨z, hz, hn⟩ := exists_resolvent_sq_preimage_neg_heat_integral g o
    (fun _ => Δ α) (ε := 1) (t := 2) (A := A) (by norm_num)
    continuousOn_const (fun _ _ => le_rfl)
  have hd : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hd] at h hn
  refine ⟨z, hz.trans h.symm, hz, ?_⟩
  simpa only [mul_one] using hn
