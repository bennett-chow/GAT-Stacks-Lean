import Continuation.SignatureVolumeIntegral.Volume
import Smoothability.Topology.RiemannianChartDensityBound

/-! Two-sided comparison of the actual metric volume and coordinate Haar integrals. -/
noncomputable section
open Bundle MeasureTheory Set TauCeti DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Within a compact chart patch, lower and upper constants work on every measurable
subset and for every nonnegative integrand, including nonintegrable ones. -/
theorem exists_compact_chart_lintegral_comparison (g : SmoothRiemannianMetric I M) (a : M)
    {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ U ⊆ K, MeasurableSet U → ∀ f : M → ℝ≥0∞,
      let z := ∫⁻ y in (extChartAt I a) '' U, f ((extChartAt I a).symm y)
        ∂(Module.finBasis ℝ E).addHaar
      ENNReal.ofReal m * z ≤ ∫⁻ x in U, f x ∂riemannianVolumeMeasure I M g ∧
        (∫⁻ x in U, f x ∂riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal B * z := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨m, B, hm, hB, hmb⟩ := Smoothability.exists_compact_chartVolumeDensity_bounds a hK hKa
  refine ⟨m, B, hm, hB, fun U hUK hU f => ?_⟩
  let χ := extChartAt I a
  have hsrc : U ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hUK.trans hKa
  have hχ : U ⊆ χ.source := by simpa only [χ, extChartAt_source] using hsrc
  have hmeas := hU.image_extChartAt a hχ
  dsimp only
  rw [riemannianVolumeMeasure_eq_riemannianVolume g,
    setLIntegral_riemannianVolume_of_subset hsrc hU,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply setLIntegral_mono' hmeas
    rintro _ ⟨x, hx, rfl⟩
    rw [(extChartAt I a).left_inv (hχ hx)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hmb x (hUK hx)).1) le_rfl zero_le zero_le
  · apply setLIntegral_mono' hmeas
    rintro _ ⟨x, hx, rfl⟩
    rw [(extChartAt I a).left_inv (hχ hx)]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal (hmb x (hUK hx)).2) le_rfl zero_le zero_le

end DifferentialGeometry.Integral.Measure
