/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests

/-! # Actual moving-volume integrals over a fixed compact set -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint continuity only on the original compact time-space set gives
continuity of its actual moving-volume integral. No boundary regularity of the
compact spatial set, or extension of the scalar field, is required. -/
theorem continuousOn_setIntegral_moving_volume_compact
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) {F : ℝ → M → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (J ×ˢ K)) :
    ContinuousOn (fun t => ∫ x in K, F t x ∂riemannianVolumeMeasure I M (g t)) J := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  let A (t : ℝ) (x : M) := riemannianVolumeDensity q (g t) x * F t x
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  have hA : ContinuousOn (Function.uncurry A) (J ×ˢ K) :=
    (hρ.mono (prod_mono_right (subset_univ K))).mul hF
  obtain ⟨B, hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn hA
  have hc : ContinuousOn (fun t => ∫ x in K, A t x ∂μ) J := by
    apply continuousOn_of_dominated (bound := fun _ => B)
    · intro t ht
      exact (hA.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht, hx⟩)).aestronglyMeasurable hK.measurableSet
    · intro t ht
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hB (t, x) ⟨ht, hx⟩
    · exact integrable_const B
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hA.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hx⟩)
  apply hc.congr
  intro t _
  change (∫ x in K, F t x ∂riemannianVolumeMeasure I M (g t)) =
    ∫ x in K, A t x ∂μ
  rw [← integral_indicator hK.measurableSet,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)]
  rw [← integral_indicator hK.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ K
    · simp only [indicator_of_mem hx, smul_eq_mul, A]
    · simp only [indicator_of_notMem hx, smul_zero]

end RicciFlow.Analysis.Integration.Measure
