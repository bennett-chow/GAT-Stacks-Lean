/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingEnergyVariation

/-! # Uniform bounds for the genuine metric terms in the energy identities -/

set_option autoImplicit false
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- The actual volume rate is jointly continuous on the regular time domain. -/
theorem continuousOn_metricVolumeRate {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => metricVolumeRate g p.1 p.2) (D.regular ×ˢ univ) := by
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular
    (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  exact continuousOn_const.mul
    (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn D.regular_isOpen hgram)

/-- Smooth metric geometry supplies uniform bounds for the actual volume rate
and the actual Dirichlet metric error, before any scalar solution is chosen. -/
theorem exists_metric_energy_bounds {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ t ∈ K, ∀ x : M,
      |metricVolumeRate g t x| ≤ A ∧ ∀ v : TangentSpace I x,
      metricVolumeRate g t x * (g t).inner x v v -
        deriv (fun s => (g s).inner x) t v v ≤ B * (g t).inner x v v := by
  obtain ⟨R, hR⟩ := (hK.prod isCompact_univ).bddAbove_image
    ((continuousOn_metricVolumeRate hg).mono (prod_mono hKreg Subset.rfl)).norm
  obtain ⟨C, hC, hmetric⟩ := hg.exists_inner_time_deriv_bound hK hKreg
  refine ⟨max R 0, le_max_right _ _, max R 0 + C, add_nonneg (le_max_right _ _) hC, ?_⟩
  intro t ht x
  have hrate : |metricVolumeRate g t x| ≤ max R 0 :=
    (hR ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)
  refine ⟨hrate, fun v => ?_⟩
  have hnonneg := metric_inner_self_nonneg (g t) x v
  have hupper := mul_le_mul_of_nonneg_right (le_abs_self _ |>.trans hrate) hnonneg
  have hlower := neg_abs_le (deriv (fun s => (g s).inner x) t v v)
  have hb := hmetric t ht x v
  nlinarith

end RicciFlow.Analysis.Parabolic
