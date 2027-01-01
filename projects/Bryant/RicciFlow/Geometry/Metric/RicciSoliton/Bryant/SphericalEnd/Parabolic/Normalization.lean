/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalGauge

/-! # Hamilton normalization preserves the actual pointed parabolic blowdowns

The inverse metric scale in the gradient exactly cancels the change of the soliton clock.
The time-dependent metrics agree as smooth metric fields on the original marked manifold.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped ContDiff Manifold Topology
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  (g : SmoothRiemannianMetric I₄ M)

/-- The scalar-curvature scale product used to select the cylinder is invariant. -/
theorem normalized_scale_mul_scalar {c : ℝ} (hc : 0 < c) (r : ℝ) (x : M) :
    (c*r) * metricScalarAt (scaleMetric c hc g) x = r * metricScalarAt g x := by
  rw [metricScalarAt_scaleMetric]
  field_simp [hc.ne']

variable [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  (f : C^∞⟮I₄, M; ℝ⟯) (hg : RiemannianMetricComplete g) (hs : gradientRicciSoliton g (-f) 0)
  {c : ℝ} (hc : 0 < c) (a : ℝ)
local notation "g'" => scaleMetric c hc g
local notation "F" => (f - ContMDiffMap.const a)
local notation "hg'" => hg.scaleMetric c hc
local notation "hs'" => steady_scale_shift hs a hc

/-- The actual soliton diffeomorphisms agree after changing the clock by the metric scale. -/
theorem normalized_canonical_diffeomorph (t : ℝ) :
    canonicalFlowDiffeomorph g' (-F) 0 hg' hs' (c*t) =
      canonicalFlowDiffeomorph g (-f) 0 hg hs t := by
  ext x
  rw [canonicalFlowDiffeomorph_apply,canonicalFlowDiffeomorph_apply]
  let γ u := canonicalFlowMap g' (-F) 0 hg' hs' u x
  let η u := canonicalFlowMap g (-f) 0 hg hs u x
  let V y := gradFun g (fun z => -f z) y
  let V' y := gradFun g' (fun z => -(f z-a)) y
  have hgrad (y : M) : c • V' y = V y := by
    have hscale := gradientFun_scale c hc g (fun z => -(f z-a)) y
    change c • gradFun g' (fun z => -(f z-a)) y = gradFun g (fun z => -f z) y
    rw [show gradFun g' (fun z => -(f z-a)) y = _ from hscale, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
    have hdf : MDifferentiableAt I₄ 𝓘(ℝ) (fun z => f z-a) y :=
      (f.contMDiff.mdifferentiable (by simp) y).sub mdifferentiableAt_const
    change gradFun g (fun z => -(f z-a)) y = gradFun g (fun z => -f z) y
    rw [gradFun_neg g hdf,
      gradFun_sub g (f.contMDiff.mdifferentiable (by simp) y) mdifferentiableAt_const,
      Operator.gradFun_const, sub_zero, gradFun_neg g (f.contMDiff.mdifferentiable (by simp) y)]
  have hγ : IsMIntegralCurve γ V' := curveAt_integralCurve _ _ x
  have hη : IsMIntegralCurve η V := curveAt_integralCurve _ _ x
  have hscaled : IsMIntegralCurve (fun u => γ (u*c)) V := by
    have hfield : c • V' = V := funext hgrad
    simpa only [Function.comp_def,hfield] using hγ.comp_mul c
  have hi : γ (0*c) = η 0 := by
    simp only [γ,η,zero_mul,canonicalFlowMap_zero,id_eq]
  have he := integralCurve_eq_of_agree (t₀ := 0) V
    ((gradFun_contMDiff_total_section g (-f).contMDiff).of_le (by simp)) hscaled hη hi
  simpa only [mul_comm t c] using congrFun he t

/-- A normalized canonical slice at time `c*t` is exactly `c` times the original slice at `t`. -/
theorem normalized_canonical_metric (t : ℝ) :
    canonicalMetricFamily g' (-F) 0 hg' hs' (c*t) =
      scaleMetric c hc (canonicalMetricFamily g (-f) 0 hg hs t) := by
  rw [steady_canonical_metric_pullback,steady_canonical_metric_pullback,
    normalized_canonical_diffeomorph g f hg hs hc a]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [Diffeomorph.pullbackMetricCross_inner,scaleMetric_inner]

/-- Using `r' = c*r` gives identical pointed parabolic metrics at every real time.
The identity on the original space in particular preserves every choice of basepoint. -/
theorem normalized_pointed_parabolic_metric {r : ℝ} (hr : 0 < r) (t : ℝ) :
    scaleMetric (c*r)⁻¹ (inv_pos.mpr (mul_pos hc hr))
      (canonicalMetricFamily g' (-F) 0 hg' hs' ((c*r)*t)) =
    scaleMetric r⁻¹ (inv_pos.mpr hr) (canonicalMetricFamily g (-f) 0 hg hs (r*t)) := by
  rw [mul_assoc c r t, normalized_canonical_metric g f hg hs hc a]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  field_simp [hc.ne',hr.ne']

end BryantBlueprint.SphericalEnd
