/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.NoSingularMidpoint
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.RegularSegmentLift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularEnergy
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Zero ambient first-order slope at a genuine isolated orbifold point

The lifted differential vanishes by isotropy. The local metric quotient,
frozen metric comparison, and openness of the quotient projection transfer
this fact to distances on the original orbifold.
-/
noncomputable section
open Set Filter Manifold Metric Topology Bundle Asymptotics
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

set_option backward.isDefEq.respectTransparency false in
include g in
private theorem lift_slope_at_singular (w : SmoothFunction A) (p : X) (hp : ¬ A.Regular p)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ y in 𝓝 (A.chart p).origin,
      |w ((A.chart p).project y) - w p| ≤ δ * ‖y.val‖ := by
  let c := A.chart p
  let o := c.origin
  let u := w.lift p
  have hz := (g.gradient w).lift_eq_zero_at_singular p hp
  change gradFun (g.lift p) u o = 0 at hz
  have hzero : mfderiv model 𝓘(ℝ,ℝ) u o = 0 := by
    ext v
    have he := (inner_gradFun (g.lift p) u o v).symm
    rw [hz,map_zero] at he
    exact he
  have md := (u.contMDiff.mdifferentiable (by simp) o).hasMFDerivAt
  rw [hzero] at md
  let F := writtenInExtChartAt model 𝓘(ℝ,ℝ) o u
  have hF : HasFDerivAt F (0 : V →L[ℝ] ℝ) (0 : V) := by
    have hd := md.2
    simp only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,
      show Set.range (model : V → V) = univ from Set.range_id,hasFDerivWithinAt_univ] at hd
    exact hd
  have hev := hF.isLittleO.bound hδ
  have hcont : Tendsto (fun y : c.Domain => y.val) (𝓝 o) (𝓝 (0 : V)) :=
    continuous_subtype_val.continuousAt
  have hu (y : c.Domain) : F y.val = w (c.project y) := by
    change u ((extChartAt model o).symm y.val) = _
    rw [extChartAt_opens_symm_apply]
    rfl
  have huo : F 0 = w p := (hu o).trans (congrArg w (A.center p))
  filter_upwards [hcont hev] with y hy
  change ‖F y.val - F 0 - (0 : V →L[ℝ] ℝ) (y.val-0)‖ ≤ δ * ‖y.val - 0‖ at hy
  simpa only [zero_apply,sub_zero,hu,huo,Real.norm_eq_abs] using hy

/-- At each chart center the ordinary coordinate norm is bounded by a
constant times actual distance from the center of the orbifold. -/
private theorem exists_chart_norm_le_dist
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (p : X) :
    ∃ C > (0 : ℝ), ∀ᶠ y in 𝓝 (A.chart p).origin,
      ‖y.val‖ ≤ C * dist p ((A.chart p).project y) := by
  let c := A.chart p
  let o := c.origin
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let L : V ≃L[ℝ] E := (euclideanNormalFrame (g.lift p) o).symm
  have hnorm (v : V) : g.centerNorm p v = ‖L v‖ := by
    have h := euclideanNormalFrame_inner (g.lift p) o (L v) (L v)
    change (g.lift p).inner o (L.symm (L v)) (L.symm (L v)) = inner ℝ (L v) (L v) at h
    rw [L.symm_apply_apply,real_inner_self_eq_norm_sq] at h
    exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))
  obtain ⟨U,hU,hq⟩ := g.exists_chartEDist_quotient_nhds p
  obtain ⟨N,hN,hfr⟩ := g.exists_chartEDist_centerNorm_nhds p (k := 2) (by norm_num)
  let T := ‖L.symm.toContinuousLinearMap‖
  have hT : 0 ≤ T := norm_nonneg _
  refine ⟨2*T+1,by linarith,?_⟩
  filter_upwards [hU,hN] with y hyU hyN
  have ho (a : c.group) : c.move a.val o = o := Subtype.ext (map_zero a.val)
  have h := hq o (mem_of_mem_nhds hU) y hyU
  change g.lengthEDist (c.project o) (c.project y) = ⨅ a : c.group,
    g.chartEDist p (c.move a.val o) y at h
  simp only [ho,iInf_const,show c.project o = p from A.center p] at h
  have hw := (hfr o (mem_of_mem_nhds hN) y hyN).2
  change ENNReal.ofReal (g.centerNorm p (0-y.val)) ≤ ENNReal.ofReal 2 * g.chartEDist p o y at hw
  rw [hnorm,zero_sub,map_neg,norm_neg,← h,← hd,edist_dist,
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))] at hw
  have hlow := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hw
  have hcoe := L.symm.toContinuousLinearMap.le_opNorm (L y.val)
  change ‖L.symm (L y.val)‖ ≤ T * ‖L y.val‖ at hcoe
  rw [L.symm_apply_apply] at hcoe
  have hh := mul_le_mul_of_nonneg_left hlow hT
  nlinarith only [hcoe,hh,dist_nonneg (x := p) (y := c.project y)]

/-- A smooth orbifold function has arbitrarily small metric slope at every
isolated singular point, relative to the original ambient length distance. -/
theorem eventually_abs_sub_le_dist_at_singular
    (hd : ∀ x y, edist x y = g.lengthEDist x y)
    (w : SmoothFunction A) (p : X) (hp : ¬ A.Regular p) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 p, |w y - w p| ≤ δ * dist p y := by
  obtain ⟨C,hC,hD⟩ := g.exists_chart_norm_le_dist hd p
  have h := g.lift_slope_at_singular w p hp (δ / C) (div_pos hδ hC)
  have hl : ∀ᶠ u in 𝓝 (A.chart p).origin,
      |w ((A.chart p).project u) - w p| ≤ δ * dist p ((A.chart p).project u) := by
    filter_upwards [h,hD] with u hu hu'
    have hh := mul_le_mul_of_nonneg_left hu' (div_nonneg hδ.le hC.le)
    rw [← mul_assoc,div_mul_cancel₀ δ hC.ne'] at hh
    exact hu.trans hh
  have hm := (A.chart p).open_project.map_nhds_eq (A.chart p).continuous_project.continuousAt
    (x := (A.chart p).origin)
  rw [A.center] at hm
  rw [← hm]
  exact hl

end BryantOrbifold.RiemannianMetric
