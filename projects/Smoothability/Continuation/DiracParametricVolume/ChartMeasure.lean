import Continuation.DiracParametricVolume.ChartDensityContinuity
import Continuation.SpinCCompatibility.VolumeChartCompatibility

/-! Integration against the original chart measure with its own chosen-basis density. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal chart measure integrates using its original weighted Haar measure. -/
theorem chartLocalMeasure_lintegral (g : SmoothRiemannianMetric I M) (a : M)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(chartLocalMeasure g a) =
      ∫⁻ y in (extChartAt I a).target,
        ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm y)) *
          F ((extChartAt I a).symm y) ∂(modelHaar (E := E)) := by
  let μ := (modelHaar (E := E)).restrict (extChartAt I a).target
  have ht := TauCeti.measurableSet_extChartAt_target (I := I) a
  have he : AEMeasurable (extChartAt I a).symm μ :=
    (continuousOn_extChartAt_symm a).aemeasurable ht
  have hd : AEMeasurable
      (fun y => ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm y))) μ := by
    apply ContinuousOn.aemeasurable _ ht
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply (continuousOn_chartDensity g a).comp (continuousOn_extChartAt_symm a)
    intro y hy
    simpa only [extChartAt_source] using (extChartAt I a).map_target hy
  unfold chartLocalMeasure
  rw [lintegral_map' hF.aemeasurable (he.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hd
    (show AEMeasurable (fun y => F ((extChartAt I a).symm y)) μ from hF.comp_aemeasurable he)

/-- Restriction is represented by the same target-side indicator, with no measure change. -/
theorem chartLocalMeasure_setLintegral_indicator (g : SmoothRiemannianMetric I M) (a : M)
    {U : Set M} (hU : MeasurableSet U) {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in U, F x ∂(chartLocalMeasure g a) =
      ∫⁻ y in (extChartAt I a).target,
        ENNReal.ofReal (chartDensity g a ((extChartAt I a).symm y)) *
          U.indicator F ((extChartAt I a).symm y) ∂(modelHaar (E := E)) := by
  rw [← lintegral_indicator hU]
  exact chartLocalMeasure_lintegral g a (hF.indicator hU)

end DifferentialGeometry.Integral.Measure
