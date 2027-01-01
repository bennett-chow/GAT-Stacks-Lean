import Continuation.SignatureHodgeDuhamel.Evolution
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Positive lower endpoints in the native Hodge variation-of-constants formula. -/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Interval
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Exact native heat minus the smooth column is minus its propagated Hodge residual on
the same original interval, including a degenerate interval. -/
theorem twoFormHeatSemigroup_sub_smoothTrajectory_eq_integral_from
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (P F : ℝ → DifferentialForm I M 2) {ε t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t)
    (hF : ContinuousOn (fun r => smoothFormToAlternatingL2 g 2 (F r)) (Ioi 0))
    (hd : ∀ r > 0, HasDerivAt (fun s => smoothFormToAlternatingL2 g 2 (P s))
      (smoothFormToAlternatingL2 g 2 (F r) -
        smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (P r))) r) :
    let S := twoFormHeatSemigroup g o
    let j := smoothFormToAlternatingL2 g 2
    S (t - ε) (j (P ε)) - j (P t) = -(∫ s in ε..t, S (t - s) (j (F s))) := by
  let S := twoFormHeatSemigroup g o
  let j := smoothFormToAlternatingL2 g 2
  let hT := sub_nonneg.mpr hεt
  have hmap : MapsTo (fun r : ℝ => r + ε) (Icc 0 (t - ε)) (Ioi 0) :=
    fun r hr => lt_add_of_nonneg_of_lt hr.1 hε
  have hP : ContinuousOn (fun s => j (P s)) (Ioi 0) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have h := twoFormHeatSemigroup_sub_smoothTrajectory_eq_integral g o (P ε) (fun r => P (r + ε))
    (R := fun r => j (F (r + ε))) hT
    (hP.comp (continuous_id.add continuous_const).continuousOn hmap)
    (hF.comp (continuous_id.add continuous_const).continuousOn hmap)
    (by rw [zero_add]) (fun s hs =>
      (hd (s + ε) (lt_add_of_nonneg_of_lt hs.1.le hε)).comp_add_const s ε)
  change S (t - ε) (j (P ε)) - j (P t) = _
  rw [sub_add_cancel] at h
  refine h.trans (congrArg Neg.neg ?_)
  calc
    _ = ∫ s in (0 : ℝ)..t - ε, S (t - (s + ε)) (j (F (s + ε))) := by
      apply intervalIntegral.integral_congr
      intro s _
      exact congrArg (fun r : ℝ => S r (j (F (s + ε)))) (by ring : t - ε - s = t - (s + ε))
    _ = _ := by
      have he := intervalIntegral.integral_comp_add_right
        (f := fun r => S (t - r) (j (F r))) (a := 0) (b := t - ε) ε
      simpa only [zero_add, sub_add_cancel] using he

end IndexTheory.Analysis
