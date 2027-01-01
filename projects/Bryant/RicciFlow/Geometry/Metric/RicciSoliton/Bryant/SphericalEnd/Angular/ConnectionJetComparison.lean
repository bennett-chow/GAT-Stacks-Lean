/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ConnectionJetIntegration
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Bundle.Frame

/-! # Comparison of jets in a small neighbourhood of an angular metric -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompleteSpace E] [I.Boundaryless]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Fiber" => TangentSpace I
local notation "Field" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

omit [I.Boundaryless] in
/-- A uniform, order-dependent constant compares the jets of an arbitrary
two-tensor in two metrics. Closeness is measured only in the initial metric. -/
theorem exists_tensor_speed_comparison_of_small_metric_jets (p : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (R g : Metric),
      (∀ x : M, ∀ j ≤ p, metricDerivNorm j g R R x ≤ 1 / 4) →
      ∀ (h : Field 2), ∀ j ≤ p, ∀ x : M,
        tensor02CovDerivNormWith j h R R x ≤
          D * ∑ k ∈ Finset.range (p+1), tensor02CovDerivNormWith k h g g x := by
  obtain ⟨C, B, hC, hB, H⟩ := exists_uniform_reference_bounds_of_scaled_metric_jets
    (I := I) (M := M) p (qmax := 1) zero_lt_one
  obtain ⟨D, hD, HD⟩ := exists_uniform_tensor02_covariant_norm_reference_bound
    (I := I) (M := M) p hC hB
  refine ⟨D, hD, fun R g hlocal => ?_⟩
  have hscale : scaleMetric 1 zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner fun x v w => by simp [scaleMetric_inner]
  obtain ⟨he, hj⟩ := H univ isOpen_univ g R 1 zero_lt_one le_rfl le_rfl
    (fun x _ j hj => by simpa only [hscale] using hlocal x j hj)
  exact fun h j hj' x => HD univ isOpen_univ g R he hj h j hj' x (mem_univ _)

/-- Smoothness tested on time-independent vector fields implies continuity of
each fixed-reference global angular seminorm on a compact link. -/
theorem continuousOn_metricJetSup_of_smooth_pairs [CompactSpace M]
    (g : ℝ → Metric) (R : Metric) {J : Set ℝ}
    (hs : ∀ t ∈ J, ∀ (Y Z : ContMDiffSection I E ∞ Fiber), ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    (k : ℕ) : ContinuousOn (fun t => metricDerivNormSupOn univ k (g t) R R) J := by
  apply metricDerivNormSupOn_continuousOn g (fun _ => R) (fun _ => R) (U := univ)
    _ isCompact_univ (subset_univ _) k
  intro x _
  refine ⟨(extChartAt I x).target, isOpen_extChartAt_target x, mem_extChartAt_target x,
    Subset.rfl, fun i j => ?_⟩
  let e := trivializationAt E Fiber x
  have hgram : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j) (J ×ˢ e.baseSet) := by
    intro p hp
    obtain ⟨Y, hY⟩ := exists_contMDiffSection_eqOn_nhd
      (s := fun i => chartBasisVecFiber (I := I) x i)
      (fun k => chartBasisVec_contMDiffOn (I := I) x k) e.open_baseSet hp.2
    apply ((hs p.1 hp.1 (Y i) (Y j) p.2).congr_of_eventuallyEq _).contMDiffWithinAt
    filter_upwards [(continuous_snd.tendsto p).eventually hY] with q hq
    simp only [chartGramMatrix_apply, hq]
  have harg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ,E)) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × E => (p.1, (extChartAt I x).symm p.2)) (J ×ˢ (extChartAt I x).target) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm x).comp contMDiffOn_snd
      (fun _ hp => hp.2))
  have hc := hgram.comp harg (fun p hp =>
    ⟨hp.1, extChartAt_symm_mem_trivializationAt_baseSet x hp.2⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
  have hR : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE R x i j z.2)
      (J ×ˢ (extChartAt I x).target) :=
    (chartGramOnE_contDiffOn R x i j).comp contDiffOn_snd (fun _ hz => hz.2)
  exact ⟨hc.contDiffOn,hR,hR⟩

end BryantBlueprint.SphericalEnd
