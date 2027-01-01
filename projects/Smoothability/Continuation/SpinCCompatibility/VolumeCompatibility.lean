import Continuation.SpinCCompatibility.VolumeChartCompatibility
import Continuation.SpinCCompatibility.PartitionMeasureCompatibility
import Smoothability.Topology.TangentSpinorIntegral

/-! # The literal donor volume equals the original metric volume on compact manifolds -/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace Smoothability.SpinSpinCCompatibility

section Borel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] (g : DifferentialGeometry.SmoothRiemannianMetric I M)

local instance VolumeCompatibility_local_1
    : MeasurableSpace M := borel M
local instance VolumeCompatibility_local_2
    : BorelSpace M := ⟨rfl⟩

/-- Summing the literal donor chart measures against a subordinate partition gives Tau's volume. -/
theorem donorRiemannianMeasure_eq (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun a : M => (chartAt H a).source)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    DifferentialGeometry.Integral.Measure.riemannianMeasure g ρ = TauCeti.riemannianVolume I M := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  unfold DifferentialGeometry.Integral.Measure.riemannianMeasure
  calc
    _ = Measure.sum (fun a => (TauCeti.riemannianVolume I M).withDensity
        (fun x => ENNReal.ofReal (ρ a x))) := by
      apply congrArg Measure.sum
      funext a
      rw [donorChartMeasure_eq_accepted g a, ← TauCeti.riemannianVolume_restrict_source]
      exact partition_restrict_withDensity ρ _
        (fun a => (chartAt H a).open_source.measurableSet) hρ _ a
    _ = TauCeti.riemannianVolume I M := sum_partition_withDensity ρ _

/-- The chosen donor partition and its exact volume producer give the same actual measure. -/
theorem donorVolume_eq_accepted [T2Space M] :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g =
      TauCeti.riemannianVolume I M :=
  donorRiemannianMeasure_eq g (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M)

end Borel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M)

/-- The original volume agrees with the donor volume under the identity Borel-space transport. -/
theorem original_metricVolume_eq_donor :
    let : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.metricVolume = @Measure.map M M (borel M) ‹MeasurableSpace M› (fun x : M => x)
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric) := by
  let : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
  borelize M
  change s.metricVolume = Measure.map id
    (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M s.metric)
  rw [Measure.map_id]
  exact (donorVolume_eq_accepted s.metric).symm

end Smoothability.SpinSpinCCompatibility
