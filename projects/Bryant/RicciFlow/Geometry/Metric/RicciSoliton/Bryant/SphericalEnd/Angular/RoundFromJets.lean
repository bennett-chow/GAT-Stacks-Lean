/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.SmoothLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.GaussLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.Estimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.VelocityNorm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.LevelSmoothness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ConnectionJetBootstrap

/-! # Obtaining one round marking from bounded fixed-background level derivatives

The curvature limits enter twice. They give convergence of lengths under the
normal evolution, then identify the sectional curvature of the resulting limit
through the Gauss equation. The change of angular variables is independent of
height. Compactness of the high potential bands follows from the normal chart.
-/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
local notation "L∞" => comap (norm : V → ℝ) atTop
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- A single angular diffeomorphism realizes smooth round convergence of
all transported levels and preserves the leading scalar limit and curvature jets. -/
theorem exists_round_marking_of_level_jet_bounds
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ)))
    (ref : SmoothRiemannianMetric (𝓡 3) S)
    (hj : ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ s : ℝ in atTop, ∀ q : S,
      metricCovDerivNorm j (C.normalizedLevelMetric s) ref q ≤ B) :
    ∃ (D : NormalEndChart g f) (ψ : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S), D.start = C.start ∧
      (∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ) ∧ D.IntrinsicRoundLimit ∧
      Tendsto (fun x => ‖x‖ * metricScalarAt g (D.chart x)) L∞ (𝓝 (3 / 2 : ℝ)) ∧
      D.ScaledCurvatureEstimates := by
  obtain ⟨L,hL⟩ := C.exists_smooth_limit_of_level_jet_bounds hs C.compactTailBands hc
    hR hlap hric ref hj
  have hsec := C.fixed_limit_curvature_one hs hc hR hlap hric L (hL 2)
  obtain ⟨D,ψ,hstart,hmap,hround⟩ := C.exists_intrinsicRoundLimit_of_constant_curvature L hL hsec
  have hlead := C.scalar_leading_of_cylindrical_curvature hs.soliton hR
    (Eventually.of_forall fun x => hs.scalar_pos (C.chart x)) hlap hric
  exact ⟨D,ψ,hstart,hmap,hround,C.change_marking_curvature D hmap hlead hc⟩

/-- Uniform bounds on the spatial derivatives of the scaled normal velocity in the
moving intrinsic metrics suffice for one round marking throughout the end. -/
theorem exists_round_marking_of_intrinsic_velocity_bounds
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ)))
    (hj : ∀ j : ℕ, 0 < j → ∃ B ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ q : S,
      s * tensor02CovDerivNormWith j (C.levelMetricVelocity s) (C.normalizedLevelMetric s)
        (C.normalizedLevelMetric s) q ≤ B) :
    ∃ (D : NormalEndChart g f) (ψ : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S), D.start = C.start ∧
      (∀ s > C.start, D.levelSphereMap s = C.levelSphereMap s ∘ ψ) ∧ D.IntrinsicRoundLimit ∧
      Tendsto (fun x => ‖x‖ * metricScalarAt g (D.chart x)) L∞ (𝓝 (3 / 2 : ℝ)) ∧
      D.ScaledCurvatureEstimates := by
  let ref := roundMetric (E := V) (n := 3)
  apply C.exists_round_marking_of_level_jet_bounds hs hc hR hlap hric ref
  apply SphericalEnd.fixed_metric_jet_bounds_of_speed_rates C.normalizedLevelMetric
    C.levelMetricVelocity ref (by norm_num : (0 : ℝ) < 1 / 8) _ _
    (C.levelMetricVelocity_zeroth_rate hs C.compactTailBands hc hR hlap hric) hj
  · filter_upwards [eventually_gt_atTop C.start,
      eventually_comap.mp (hR.eventually_lt_const zero_lt_one)] with s hst hsmall
    exact C.hasDerivAt_normalizedLevelMetric hs hst fun q => hsmall _
      (by simp [norm_smul, norm_eq_of_mem_sphere q, abs_of_pos (C.start_pos.trans hst)])
  · exact (eventually_gt_atTop C.start).mono fun _ ht => C.normalizedLevelMetric_joint_smooth ht

end BryantBlueprint.NormalEndChart
