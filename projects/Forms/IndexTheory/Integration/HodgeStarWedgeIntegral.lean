import IndexTheory.Geometry.SmoothHodgeStar
import IndexTheory.Geometry.MetricHodgeWedgePairing
import IndexTheory.Integration.MetricFormL2Pairing

/-! # Integration of the actual wedge-star pairing -/
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral of the actual smooth wedge-star product equals the established
exterior L² pairing. The displayed degree transport has no permutation sign. -/
theorem integralTopForm_wedge_metricHodgeStar {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α β : DifferentialForm I M k) :
    integralTopForm g o (DifferentialForm.reindex (finCongr hkl)
      (DifferentialForm.wedge α (metricHodgeStar hkl g o β))) =
      metricFormL2Inner g α β := by
  subst n
  simp only [finCongr_refl, DifferentialForm.reindex_refl]
  unfold integralTopForm metricFormL2Inner
  apply integral_congr_ae
  filter_upwards with x
  apply topFormDensity_eq_of_eq_smul
  change ContinuousAlternatingMap.wedgeProduct (α x) (metricHodgeStar rfl g o β x)
    (ContinuousLinearMap.mul ℝ ℝ) = _
  rw [metricHodgeStar_apply]
  exact wedge_metricHodgeStarAt g o x (α x) (β x)

end IndexTheory
