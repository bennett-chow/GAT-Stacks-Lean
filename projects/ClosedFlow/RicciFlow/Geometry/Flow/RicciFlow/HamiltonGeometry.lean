/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.MetricComparison
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Curvature.Metric.ScalarGradientBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! # Actual Ricci-flow geometry for the Hamilton estimate -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

omit [SigmaCompactSpace M] [PreconnectedSpace M] in
/-- A bound on the actual Riemann norm gives the quadratic absolute Ricci bound. -/
theorem abs_ricci_le_of_curvature_bound (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ Module.finrank ℝ E) {B : ℝ}
    (hRm : ∀ x, curvDerivNorm 0 g x ≤ B) (x : M) (v : TangentSpace I x) :
    |ricciTensor g x v v| ≤ ((Module.finrank ℝ E : ℝ) - 1) * B * g.inner x v v := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnR : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    exact sub_nonneg.mpr (by exact_mod_cast hn)
  have hv : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  exact (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm g x v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm x) hnR) hv)

omit [SigmaCompactSpace M] [PreconnectedSpace M] in
/-- The actual forward volume rate is bounded by the scalar curvature contraction. -/
theorem abs_volume_rate_le_of_curvature_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b B : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : M) :
    |(1 / 2) * traceTimeDerivMetric I g t x| ≤ (Module.finrank ℝ E : ℝ)^2 * B := by
  have hpde := fun y v w => (hflow.equation t ⟨ht.1.le, ht.2.le⟩ y v w).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  have he : (1 / 2 : ℝ) * (-2 * metricScalarAt (g t) x) = -metricScalarAt (g t) x := by ring
  rw [he, abs_neg]
  exact (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g t) x).trans
    (mul_le_mul_of_nonneg_left (hRm t ⟨ht.1.le, ht.2.le⟩ x) (sq_nonneg _))

/-- Actual completeness and bounded curvature produce all reference metric
comparison and lower Ricci inputs for the local analytic estimates. -/
theorem hamilton_reference_geometry
    (g : ℝ → SmoothRiemannianMetric I M) {a b B : ℝ}
    (hab : a < b) (hn : 1 ≤ Module.finrank ℝ E) (hB : 0 ≤ B)
    (hflow : IsRicciFlowOn g (Icc a b)) (hc : RiemannianMetricComplete (g b))
    (hRm : ∀ t ∈ Icc a b, ∀ x, curvDerivNorm 0 (g t) x ≤ B) :
    let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn
      (g b) univ (-κ) ∧
    ∃ Λ : ℝ, 1 ≤ Λ ∧
      (∀ t ∈ Icc a b, ∀ x, ∀ v : TangentSpace I x,
        (g b).inner x v v ≤ Λ * (g t).inner x v v) ∧
      (∀ t ∈ Icc a b, ∀ x, ∀ v : TangentSpace I x,
        (g t).inner x v v ≤ Λ * (g b).inner x v v) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let κ := ((Module.finrank ℝ E : ℝ) - 1) * B
  have hκ : 0 ≤ κ := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hB
  have hbb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hcmp := (metric_comparison_and_compact_tubes_of_rmNorm_le S hS hab.le hB
    (Subset.refl _) (Subset.refl _)
    (fun t ht x => by
      simpa only [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
        using hRm t ht x) hbb hc).1
  have hbound (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b)
      (x : M) (v : TangentSpace I x) :
      (g s).inner x v v ≤ Real.exp (2 * κ * (b - a)) * (g t).inner x v v := by
    apply (hcmp s hs t ht x v).2.trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg (g t) x v)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hκ)
    exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩
  refine ⟨?_, Real.exp (2 * κ * (b - a)), ?_, ?_, ?_⟩
  · intro x _ v
    have hh := (abs_le.mp (abs_ricci_le_of_curvature_bound (g b) hn (hRm b hbb) x v)).1
    simpa only [neg_mul] using hh
  · exact Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hκ) (sub_nonneg.mpr hab.le))
  · intro t ht x v
    exact hbound b hbb t ht x v
  · intro t ht x v
    exact hbound t ht b hbb x v

end RicciFlow.Geometry.Flow
