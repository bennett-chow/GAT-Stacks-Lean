/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral

/-! # Moving-volume integrals over measurable relatively compact sets -/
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

/-- A measurable set contained in a compact set has continuous actual moving-
volume integrals for a jointly continuous field on the original compact slab.
The set may be open and no regularity or null-measure condition on its boundary
is required. -/
theorem continuousOn_setIntegral_moving_volume_relativelyCompact
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M)
    {V K : Set M} (hV : MeasurableSet V) (hK : IsCompact K) (hVK : V ⊆ K)
    {F : ℝ → M → ℝ} (hF : ContinuousOn (Function.uncurry F) (J ×ˢ K)) :
    ContinuousOn (fun t => ∫ x in V, F t x ∂riemannianVolumeMeasure I M (g t)) J := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hVK).trans_lt hK.measure_lt_top))
  let A (t : ℝ) (x : M) := riemannianVolumeDensity q (g t) x * F t x
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  have hA : ContinuousOn (Function.uncurry A) (J ×ˢ K) :=
    (hρ.mono (prod_mono_right (subset_univ K))).mul hF
  obtain ⟨B, hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn hA
  have hc : ContinuousOn (fun t => ∫ x in V, A t x ∂μ) J := by
    apply continuousOn_of_dominated (bound := fun _ => B)
    · intro t ht
      exact (hA.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨ht, hVK hx⟩)).aestronglyMeasurable hV
    · intro t ht
      filter_upwards [ae_restrict_mem hV] with x hx
      exact hB (t, x) ⟨ht, hVK hx⟩
    · exact integrable_const B
    · filter_upwards [ae_restrict_mem hV] with x hx
      exact hA.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, hVK hx⟩)
  apply hc.congr
  intro t _
  change (∫ x in V, F t x ∂riemannianVolumeMeasure I M (g t)) =
    ∫ x in V, A t x ∂μ
  rw [← integral_indicator hV,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)]
  rw [← integral_indicator hV]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx, smul_eq_mul, A]
    · simp only [indicator_of_notMem hx, smul_zero]

end RicciFlow.Analysis.Integration.Measure
