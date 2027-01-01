/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Compact tests against the actual moving original volume -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [TopologicalSpace P]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous compactly supported integrand remains continuous after integration
against the actual evolving volume. Only local metric smoothness on the original
time set is used, including its endpoints. -/
theorem continuousOn_integral_moving_volume_compact
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (hg : LocallySmoothOn g J)
    (q : SmoothRiemannianMetric I M) {S : Set P} {τ : P → ℝ}
    (hτ : ContinuousOn τ S) (hτJ : MapsTo τ S J)
    {F : P → M → ℝ} (hF : ContinuousOn (Function.uncurry F) (S ×ˢ univ))
    {Q : Set M} (hQ : IsCompact Q) (hFQ : ∀ p ∈ S, ∀ x ∉ Q, F p x = 0) :
    ContinuousOn (fun p => ∫ x, F p x ∂riemannianVolumeMeasure I M (g (τ p))) S := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g J hg.contMDiffOn α i j).continuousOn)
  have hρτ : ContinuousOn (fun p : P × M => riemannianVolumeDensity q (g (τ p.1)) p.2)
      (S ×ˢ univ) :=
    hρ.comp ((hτ.comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd)
      (fun p hp => ⟨hτJ hp.1, mem_univ _⟩)
  have hc := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M q) hQ (hρτ.mul hF) (by
      intro p x hp hx
      change riemannianVolumeDensity q (g (τ p)) x * F p x = 0
      rw [hFQ p hp x hx, mul_zero])
  exact hc.congr (fun p _ => by
    simpa only [smul_eq_mul] using
      integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g (τ p)) (F p))

/-- The actual moving-volume norm of a fixed continuous compact test is uniformly
bounded over every compact original time set. The ambient manifold may be noncompact. -/
theorem exists_uniform_integral_abs_compact_test
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (hg : LocallySmoothOn g J)
    (hJ : IsCompact J) (q : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B ≥ 0, ∀ s ∈ J, (∫ x, |f x| ∂riemannianVolumeMeasure I M (g s)) ≤ B := by
  have hcont := continuousOn_integral_moving_volume_compact hg q
    (τ := id) continuousOn_id (fun _ h => h)
    (F := fun _ x => |f x|) ((hf.abs.comp continuous_snd).continuousOn) hc (by
      intro _ _ x hx
      simp only [image_eq_zero_of_notMem_tsupport hx, abs_zero])
  obtain ⟨B, hB⟩ := hJ.exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, fun s hs => ?_⟩
  exact (le_abs_self _).trans ((hB s hs).trans (le_max_left _ _))

end RicciFlow.Analysis.Integration.Measure
