/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityChartEnergyCoordinate
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMetric
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-! # Uniform physical-to-chart derivative control on compact slabs -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem regularity_chart_diagonal_continuous
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × E => chartGramOnE (I := 𝓘(ℝ, E)) (G p.1) α i i p.2)
      (Icc a b ×ˢ interior (extChartAt 𝓘(ℝ, E) α).target) :=
  (chartGramOnE_contDiffOn_of_contMDiffOn (I := 𝓘(ℝ, E)) G hG.contMDiffOn α i i).continuousOn

private theorem regularity_chart_trace_euclidean_continuous
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (α : M) {K : Set EuStd}
    (hKs : K ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    ContinuousOn (fun p : ℝ × EuStd => ∑ i : Fin (Module.finrank ℝ E),
      chartGramOnE (I := 𝓘(ℝ, E)) (G p.1) α i i ((toEuclidean (E := E)).symm p.2))
      (Icc a b ×ˢ K) := by
  have hz {z : EuStd} (hzK : z ∈ K) :
      (toEuclidean (E := E)).symm z ∈ interior (extChartAt 𝓘(ℝ, E) α).target := by
    rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
    obtain ⟨y, hy, rfl⟩ := hKs hzK
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hmap : Continuous (fun p : ℝ × EuStd =>
      (p.1, (toEuclidean (E := E)).symm p.2)) :=
    continuous_fst.prodMk ((toEuclidean (E := E)).symm.continuous.comp continuous_snd)
  have hc (i : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun p : ℝ × EuStd =>
        chartGramOnE (I := 𝓘(ℝ, E)) (G p.1) α i i ((toEuclidean (E := E)).symm p.2))
        (Icc a b ×ˢ K) :=
    by
      have hm : MapsTo (fun p : ℝ × EuStd =>
          (p.1, (toEuclidean (E := E)).symm p.2)) (Icc a b ×ˢ K)
          (Icc a b ×ˢ interior (extChartAt 𝓘(ℝ, E) α).target) :=
        fun p hp => ⟨hp.1, hz hp.2⟩
      have hcomp := (regularity_chart_diagonal_continuous hG α i).comp hmap.continuousOn hm
      simpa only [Function.comp_def] using hcomp
  exact continuousOn_finsetSum Finset.univ (fun i _ => hc i)

/-- The actual diagonal chart metric trace is bounded on every compact slab. -/
theorem exists_compact_chart_metric_trace_bound
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (α : M) {K : Set EuStd}
    (hK : IsCompact K)
    (hKs : K ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc a b, ∀ z ∈ K,
      (∑ i : Fin (Module.finrank ℝ E),
        chartGramOnE (I := 𝓘(ℝ, E)) (G t) α i i ((toEuclidean (E := E)).symm z)) ≤ A := by
  have hs := regularity_chart_trace_euclidean_continuous hG α hKs
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hs
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t ht z hzK
  have hbnd : (∑ i : Fin (Module.finrank ℝ E),
      chartGramOnE (I := 𝓘(ℝ, E)) (G t) α i i ((toEuclidean (E := E)).symm z)) ≤ max B 1 := by
    apply (le_abs_self _).trans
    exact (show |∑ i : Fin (Module.finrank ℝ E),
      chartGramOnE (I := 𝓘(ℝ, E)) (G t) α i i ((toEuclidean (E := E)).symm z)| ≤ B by
        simpa only [Real.norm_eq_abs] using hB (t,z) ⟨ht,hzK⟩).trans (le_max_left _ _)
  exact hbnd

/-- One constant, chosen before every scalar slice, controls the chart
operator norm by the actual physical gradient energy throughout a compact slab. -/
theorem exists_compact_chart_derivative_energy_bound
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ}
    (hG : MetricFamilyLocallySmoothOn G a b) (α : M) {K : Set EuStd}
    (hK : IsCompact K)
    (hKs : K ⊆ toEuclidean (E := E) '' (extChartAt 𝓘(ℝ, E) α).target) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc a b, ∀ z ∈ K, ∀ u : M → ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      ‖fderiv ℝ (fun y : EuStd => scalarOnE (I := 𝓘(ℝ, E)) α u
        ((toEuclidean (E := E)).symm y)) z‖^2 ≤
        A*normGradSqFun (G t) u
          ((extChartAt 𝓘(ℝ, E) α).symm ((toEuclidean (E := E)).symm z)) := by
  obtain ⟨A, hA, hbnd⟩ := exists_compact_chart_metric_trace_bound hG α hK hKs
  refine ⟨A, hA, ?_⟩
  intro t ht z hzK u hu
  have hz : (toEuclidean (E := E)).symm z ∈ (extChartAt 𝓘(ℝ, E) α).target := by
    obtain ⟨y, hy, heq⟩ := hKs hzK
    subst z
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hy
  have hh := euclidean_chart_derivative_sq_le_gradient_energy (G t) α hu hz
  rw [mul_comm A]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (normGradSqFun_nonneg _ _ _)
  simpa only [chartGramOnE_def] using hbnd t ht z hzK

end RicciFlow.VolumeDichotomy
