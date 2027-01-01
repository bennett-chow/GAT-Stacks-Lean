/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Metric.Variance
import RicciFlow.Geometry.Metric.Family.DistanceContinuity

/-! # Actual second moments and compact metric families

The uniform bound applies to every probability and every center. It will absorb
the finitely many initial flows in a collar convergence argument.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A centered second moment is controlled by transport to its center and
the self-variance of the same probability. -/
theorem sqrt_riemannian_secondMoment_le_wasserstein_add
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M) (z : M) :
    Real.sqrt (∫ y, (riemannianEDistOf g z y).toReal ^ 2 ∂(μ : Measure M)) ≤
      (riemannianWassersteinOne g (Measure.dirac z).toProbabilityMeasure μ).toReal +
      Real.sqrt (riemannianMetricVariance g (μ : Measure M) (μ : Measure M)).toReal := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := sqrt_metricVariance_le_wassersteinOne_toReal_add
    (Measure.dirac z).toProbabilityMeasure μ
  simp only [Measure.coe_toProbabilityMeasure, metricVariance_dirac_toReal_eq_integral_sq,
    metricVariance_dirac_dirac, edist_self, zero_pow (by decide : 2 ≠ 0),
    ENNReal.toReal_zero, Real.sqrt_zero, add_zero] at h
  exact h

/-- Move the center using its actual distance to a reference point. -/
theorem sqrt_riemannian_secondMoment_le_dist_add
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M) (z O : M) :
    Real.sqrt (∫ y, (riemannianEDistOf g z y).toReal ^ 2 ∂(μ : Measure M)) ≤
      (riemannianEDistOf g z O).toReal +
      (riemannianWassersteinOne g μ (Measure.dirac O).toProbabilityMeasure).toReal +
      Real.sqrt (riemannianMetricVariance g (μ : Measure M) (μ : Measure M)).toReal := by
  apply (sqrt_riemannian_secondMoment_le_wasserstein_add g μ z).trans
  refine add_le_add ?_ le_rfl
  have h := riemannianWassersteinOne_toReal_triangle g
    (Measure.dirac z).toProbabilityMeasure (Measure.dirac O).toProbabilityMeasure μ
  simpa only [riemannianWassersteinOne_dirac_dirac,
    riemannianWassersteinOne_comm g (Measure.dirac O).toProbabilityMeasure μ] using h

/-- Every probability and every center have one second-moment bound throughout
a compact time slab of one actual smooth compact metric family. -/
theorem exists_uniform_secondMoment_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ z : M, ∀ μ : ProbabilityMeasure M,
      (∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2 ∂(μ : Measure M)) ≤ C := by
  have hcompact : IsCompact (Icc a b ×ˢ (univ : Set (M × M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (hg.continuousOn_distance hab)
  let C := max 0 B
  refine ⟨C ^ 2, sq_nonneg C, fun t ht z μ => ?_⟩
  let : PseudoMetricSpace M := (g t).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  have hi : Integrable (fun y : M => dist z y ^ 2) (μ : Measure M) :=
    ((continuous_const.dist continuous_id).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (y : M) : dist z y ^ 2 ≤ C ^ 2 := by
    apply pow_le_pow_left₀ dist_nonneg
    have hd : (riemannianEDistOf (g t) z y).toReal ≤ B :=
      hB ⟨(t,z,y), ⟨ht, mem_univ (z,y)⟩, rfl⟩
    exact hd.trans (le_max_right _ _)
  have h := integral_mono hi (integrable_const (C ^ 2)) hp
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h
end DifferentialGeometry
