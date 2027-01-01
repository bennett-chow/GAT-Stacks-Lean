import Continuation.SignatureVolumeIntegral.Partition
import Continuation.SpinCCompatibility.VolumeChartCompatibility
import Continuation.SpinCCompatibility.PartitionMeasureCompatibility

/-! Equality and local finiteness of the original partition-defined metric volume. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every genuine subordinate smooth partition gives the same metric volume,
including on noncompact sigma-compact manifolds. Both original density and
basis-normalized Haar measure are retained. -/
theorem riemannianMeasure_eq_riemannianVolume (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (hρ : ρ.IsSubordinate (fun a : M => (chartAt H a).source)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    riemannianMeasure g ρ = TauCeti.riemannianVolume I M := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  unfold riemannianMeasure
  calc
    _ = MeasureTheory.Measure.sum (fun a => (TauCeti.riemannianVolume I M).withDensity
        (fun x => ENNReal.ofReal (ρ a x))) := by
      apply congrArg MeasureTheory.Measure.sum
      funext a
      rw [Smoothability.SpinSpinCCompatibility.donorChartMeasure_eq_accepted g a,
        ← TauCeti.riemannianVolume_restrict_source]
      exact Smoothability.SpinSpinCCompatibility.partition_restrict_withDensity ρ _
        (fun a => (chartAt H a).open_source.measurableSet) hρ _ a
    _ = TauCeti.riemannianVolume I M :=
      sum_withDensity_partitionOfUnity ρ.toPartitionOfUnity _

variable [T2Space M]

/-- The original chosen-partition volume equals the native metric volume on
sigma-compact manifolds, without a compactness or Spin hypothesis. -/
theorem riemannianVolumeMeasure_eq_riemannianVolume (g : SmoothRiemannianMetric I M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    riemannianVolumeMeasure I M g = TauCeti.riemannianVolume I M :=
  riemannianMeasure_eq_riemannianVolume g (chartAtlasPOU I M)
    (chartAtlasPOU_isSubordinate I M)

/-- The original volume is locally finite; compact sets therefore have finite
original volume. This follows from equality of the actual measures. -/
theorem riemannianVolumeMeasure_isLocallyFiniteMeasure (g : SmoothRiemannianMetric I M) :
    IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [riemannianVolumeMeasure_eq_riemannianVolume g]
  infer_instance

end DifferentialGeometry.Integral.Measure
