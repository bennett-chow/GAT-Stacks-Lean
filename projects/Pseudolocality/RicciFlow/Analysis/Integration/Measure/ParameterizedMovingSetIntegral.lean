/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.MovingRelativelyCompactSetIntegral

/-! # Parameterized measurable-set integrals for actual moving volume -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrals over arbitrary measurable sets depend continuously on additional
parameters, with the volume measure evaluated at the actual continuous time
parameter. No regularity or zero-volume condition on the set boundary is used. -/
theorem continuousOn_parameterized_setIntegral_moving_volume
    {P : Type*} [TopologicalSpace P] {S : Set P}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (q : SmoothRiemannianMetric I M)
    {τ : P → ℝ} (hτ : ContinuousOn τ S) (hτJ : MapsTo τ S J)
    {V : Set M} (hV : MeasurableSet V) {F : P → M → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ univ)) :
    ContinuousOn (fun p => ∫ x in V, F p x ∂riemannianVolumeMeasure I M (g (τ p))) S := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  have hρ' : ContinuousOn (fun z : P × M => riemannianVolumeDensity q (g (τ z.1)) z.2)
      (S ×ˢ univ) :=
    hρ.comp ((hτ.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      continuous_snd.continuousOn) (fun z hz => ⟨hτJ hz.1, hz.2⟩)
  have hc := continuousOn_integral_of_compact_support (μ := μ.restrict V)
    (f := fun p x => riemannianVolumeDensity q (g (τ p)) x * F p x) isCompact_univ
    (hρ'.mul hF) (fun _ _ _ hx => (hx (mem_univ _)).elim)
  apply hc.congr
  intro p _
  change (∫ x in V, F p x ∂riemannianVolumeMeasure I M (g (τ p))) =
    ∫ x in V, riemannianVolumeDensity q (g (τ p)) x * F p x ∂μ
  rw [← integral_indicator hV,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g (τ p))]
  rw [← integral_indicator hV]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx, smul_eq_mul]
    · simp only [indicator_of_notMem hx, smul_zero]

end RicciFlow.Analysis.Integration.Measure
