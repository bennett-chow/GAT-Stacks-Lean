/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredDistanceBounds
import RicciFlow.VolumeDichotomy.CenteredPotentialLine
import RicciFlow.VolumeDichotomy.LocalSignPullback
import RicciFlow.VolumeDichotomy.LocalSignTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence

/-! # Actual centered potential bounds on a fixed open chart neighborhood -/

noncomputable section
open Filter Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

namespace CenteredSmoothFlowChart
variable (hn : normalizedGradientRicciSoliton g f) {x : ℕ → M}
  {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
  {hI : -h ≤ h}
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
    (-h) h hI r R)

private theorem denominator_ge_one {Q F : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hQ : ∀ n, m ≤ Q n)
    (hF : Tendsto F atTop atTop) : ∀ᶠ n in atTop, 1 ≤ Real.sqrt (Q n * F n) := by
  have hlarge : Tendsto (fun n => Q n * F n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hF.atTop_mul_const hm)
    filter_upwards [hF.eventually_ge_atTop 0] with n hfn
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hQ n) hfn
  exact (Real.tendsto_sqrt_atTop.comp hlarge).eventually_ge_atTop 1

/-- At time zero a single open neighborhood works for all large row indices.
Both the centered functions and the squared geometric gradient norms have
absolute constant bounds there. -/
theorem exists_open_zero_potential_bounds (hh : 0 < h)
    (hf : Tendsto (fun n => f (x n)) atTop atTop) :
    ∃ V : Set c.domain.M, IsOpen V ∧ c.domain.basepoint ∈ V ∧
      ∀ᶠ n in atTop, ∀ y ∈ V,
        |c.rowPotential hn n 0 y| ≤ 3 ∧
          normGradSqFun (c.rowMetric hn n 0) (c.rowPotential hn n 0) y ≤ 4 := by
  let Q := fun n => metricScalarAt g (x (c.seq n))
  let F := fun n => f (x (c.seq n))
  let hQ := fun n => hm.trans_le (hfloor (c.seq n))
  have hF : Tendsto F atTop atTop := hf.comp c.seq_strict.tendsto_atTop
  obtain ⟨V, hV, hx, hdist⟩ := exists_neighborhood_uniform_image_distance
    (fun n => scalarBlowupMetric hn (hQ n) 0) c.chartMap c.localDiffeo
    (c.flow.family.metric 0) c.domain.metric c.domain.basepoint
    (c.metricConvergence (s := 0) ⟨by linarith,hh.le⟩)
  refine ⟨V, hV, hx, ?_⟩
  filter_upwards [hdist, denominator_ge_one hm (fun n => hfloor (c.seq n)) hF,
    hF.eventually_gt_atTop 0] with n hd hden hfn
  intro y hy
  let z := c.chartMap n y
  let u := localSignCenteredPotential hn (Q n) (F n) 0 z
  have hd' : riemannianEDistOf (scaleMetric (Q n) (hQ n) g) (x (c.seq n)) z ≤ 2 := by
    simpa only [scalarBlowupMetric, zero_div, scalarCanonicalMetric, canonicalMetricFamily_zero,
      c.center_eq] using hd y hy
  have hu : |u| ≤ 3 := centered_value_bound_at_zero_of_scaled_distance hn _ z (hQ n) hden hd'
  refine ⟨hu, ?_⟩
  have hR : 0 ≤ metricScalarAt (c.rowMetric hn n 0) y := by
    rw [metricScalarAt_localPull]
    simp only [localSignScaledMetric, zero_div, scalarCanonicalMetric, canonicalMetricFamily_zero,
      metricScalarAt_scaleMetric]
    exact mul_nonneg (inv_nonneg.mpr (hQ n).le)
      (normalizedGradientRicciSoliton_scalar_nonneg hn _)
  rw [show normGradSqFun (c.rowMetric hn n 0) (c.rowPotential hn n 0) y = _ from
    localSign_pullback_centered_gradient_sq hn (hQ n) (hQ n) hfn _ _ y,
    localSign_potential_ratio_centered hn (hQ n) hfn 0 z]
  have ha : u / Real.sqrt (Q n * F n) ≤ 3 := (div_le_iff₀ (by linarith : 0 <
    Real.sqrt (Q n * F n))).mpr (by linarith [le_abs_self u])
  change 1 + u / Real.sqrt (Q n * F n) - _ - _ ≤ 4
  have hterm : 0 ≤ (Q n - 0)^2 * metricScalarAt (c.rowMetric hn n 0) y / (Q n * F n) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hR) (mul_pos (hQ n) hfn).le
  simp only [mul_zero, zero_div, sub_zero] at *
  linarith

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
