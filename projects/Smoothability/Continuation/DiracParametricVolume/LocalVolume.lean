import Continuation.DiracParametricVolume.ChartMeasure
import Continuation.DiracParametricVolume.PartialMeasure
import Continuation.DiracParametricVolume.CoordinateChange

/-! The original chart measure transforms by the actual raw parametric density. -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem chartLocalMeasure_lintegral_image_param
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (Ψ : OpenPartialHomeomorph E M)
    (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source)
    {s : Set E} (hs_meas : MeasurableSet s)
    (hs_source : s ⊆ Ψ.source)
    (hs_chart : ∀ w ∈ s, Ψ w ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ψ '' s, F x ∂(chartLocalMeasure (I := I) g x₀) =
      ∫⁻ w in s,
        ENNReal.ofReal (paramDensity (I := I) g Ψ w) * F (Ψ w)
        ∂(modelHaar (E := E)) := by
  have himage_meas : MeasurableSet (Ψ '' s) :=
    Ψ.measurableSet_image_of_subset_source hs_meas hs_source
  rw [chartLocalMeasure_setLintegral_indicator (I := I) g x₀ himage_meas hF]
  set V : Set E := (fun w => extChartAt I x₀ (Ψ w)) '' s with hV_def
  have hV_meas : MeasurableSet V := by
    rw [hV_def]
    exact measurableSet_coordinate_image x₀ Ψ he hs_meas hs_source hs_chart
  have hV_target : V ⊆ (extChartAt I x₀).target := by
    rw [hV_def]
    rintro y ⟨w, hw, rfl⟩
    have hxchart : Ψ w ∈ (chartAt H x₀).source := by
      simpa [trivializationAt_baseSet_eq_chartAt_source (I := I)] using
        hs_chart w hw
    have hxsrc : Ψ w ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact hxchart
    exact (extChartAt I x₀).map_source hxsrc
  have hmem : ∀ y ∈ (extChartAt I x₀).target,
      (extChartAt I x₀).symm y ∈ Ψ '' s ↔ y ∈ V := by
    intro y hy
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      refine ⟨w, hw, ?_⟩
      dsimp only
      rw [hw_eq, (extChartAt I x₀).right_inv hy]
    · rw [hV_def]
      rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      have hxchart : Ψ w ∈ (chartAt H x₀).source := by
        simpa [trivializationAt_baseSet_eq_chartAt_source (I := I)] using
          hs_chart w hw
      have hxsrc : Ψ w ∈ (extChartAt I x₀).source := by
        rw [extChartAt_source]
        exact hxchart
      simpa only [] using ((extChartAt I x₀).left_inv hxsrc).symm
  have htarget_meas : MeasurableSet (extChartAt I x₀).target :=
    TauCeti.measurableSet_extChartAt_target (I := I) x₀
  have hpt : ∀ y ∈ (extChartAt I x₀).target,
      ENNReal.ofReal (chartDensity g x₀ ((extChartAt I x₀).symm y)) *
          (Ψ '' s).indicator F ((extChartAt I x₀).symm y) =
        V.indicator
          (fun y : E =>
            ENNReal.ofReal (chartDensity g x₀ ((extChartAt I x₀).symm y)) *
              F ((extChartAt I x₀).symm y)) y := by
    intro y hy
    by_cases hyV : y ∈ V
    · have hyU : (extChartAt I x₀).symm y ∈ Ψ '' s := (hmem y hy).2 hyV
      rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyV]
    · have hyU : (extChartAt I x₀).symm y ∉ Ψ '' s := by
        intro hU
        exact hyV ((hmem y hy).1 hU)
      rw [Set.indicator_of_notMem hyU, Set.indicator_of_notMem hyV, mul_zero]
  rw [MeasureTheory.setLIntegral_congr_fun htarget_meas hpt]
  rw [MeasureTheory.setLIntegral_indicator hV_meas]
  rw [show V ∩ (extChartAt I x₀).target = V from by
    ext y
    constructor
    · exact fun hy => hy.1
    · intro hy
      exact ⟨hy, hV_target hy⟩]
  rw [hV_def]
  exact lintegral_coordinate_image_paramDensity g x₀ Ψ he hs_meas hs_source hs_chart F

end DifferentialGeometry.Integral.Measure
