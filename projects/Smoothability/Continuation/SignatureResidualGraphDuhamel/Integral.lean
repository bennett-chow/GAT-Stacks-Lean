import Continuation.SignatureResidualGraphDuhamel.Graph
import Continuation.SignatureHodgeDuhamel.Evolution

/-! The shifted-square graph norm of Duhamel integration on a positive-time interval. -/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Interval
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- The negative Duhamel correction for smooth forcing has a genuine shifted-square
preimage. Its norm is bounded by the interval length times the uniform shifted forcing norm. -/
theorem exists_resolvent_sq_preimage_neg_heat_integral (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (F : ℝ → DifferentialForm I M 2)
    {ε t A : ℝ} (hεt : ε ≤ t) :
    let B := metricHodgeLaplacianTwoForm g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • LinearMap.id
    let j := smoothFormToAlternatingL2 g 2
    ContinuousOn (fun s => j ((B ^ 2) (F s))) (Icc ε t) →
    (∀ s ∈ Icc ε t, ‖j ((B ^ 2) (F s))‖ ≤ A) →
    ∃ z : (tensorL2AlternatingProjection g 2).range,
      (twoFormCurvatureShiftedResolvent g ^ 2) z =
        -(∫ s in ε..t, twoFormHeatSemigroup g o (t - s) (j (F s))) ∧
        ‖z‖ ≤ A * (t - ε) := by
  let B := metricHodgeLaplacianTwoForm g o +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • LinearMap.id
  let j := smoothFormToAlternatingL2 g 2
  let R := twoFormCurvatureShiftedResolvent g
  let S := twoFormHeatSemigroup g o
  let X := fun s => j ((B ^ 2) (F s))
  let V := fun s => S (t - s) (X s)
  dsimp only
  intro hX hbound
  have hV : ContinuousOn V (Icc ε t) :=
    S.continuousOn_uncurry.comp ((continuous_const.sub continuous_id).continuousOn.prodMk hX)
      (fun s hs => ⟨sub_nonneg.mpr hs.2, mem_univ _⟩)
  have hint : IntervalIntegrable V volume ε t := hV.intervalIntegrable_of_Icc hεt
  refine ⟨-(∫ s in ε..t, V s), ?_, ?_⟩
  · rw [map_neg, ← (R ^ 2).intervalIntegral_comp_comm hint]
    apply congrArg Neg.neg
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hεt] at hs
    have hcomm :=
      (twoFormHeatSemigroup_commute_shiftedResolvent g o (sub_nonneg.mpr hs.2)).pow_right 2
    change (R ^ 2) (S (t - s) (X s)) = S (t - s) (j (F s))
    have he : S (t - s) ((R ^ 2) (X s)) = (R ^ 2) (S (t - s) (X s)) :=
      DFunLike.congr_fun hcomm.eq (X s)
    rw [← he, show (R ^ 2) (X s) = j (F s) from
      twoFormCurvatureShiftedResolvent_sq_smooth_shifted_sq g o (F s)]
  · rw [norm_neg, ← abs_of_nonneg (sub_nonneg.mpr hεt)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hεt] at hs
    exact (S.norm_apply_le (sub_nonneg.mpr hs.2) (X s)).trans (hbound s ⟨hs.1.le, hs.2⟩)

end IndexTheory.Analysis
