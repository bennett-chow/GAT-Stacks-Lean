/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Basic
import RicciFlow.Topology.RescaledUniformLimit

/-!
# Uniform normal geometry under parabolic spatial rescaling

Metric tangent balls are bounded in the original model norm. On each such
ball, sufficiently small square-root-time dilations lie in the actual normal
domain and the squared distance is exactly time times the metric quadratic form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Exponential
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A metric tangent ball has an explicit bound in the original model norm. -/
theorem exists_norm_bound_of_metric_quadratic_le
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ v : TangentSpace I p, g.inner p v v ≤ R ^ 2 → ‖(v : E)‖ ≤ C := by
  let c := metricCoerciveConst g p
  have hc : 0 < c := metricCoerciveConst_pos g p
  have hroot : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  refine ⟨R / Real.sqrt c, div_nonneg hR hroot.le, ?_⟩
  intro v hv
  have hco := (metricCoerciveConst_le g p (v : E)).trans hv
  have hsq : (Real.sqrt c * ‖(v : E)‖) ^ 2 ≤ R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hco
  apply (le_div_iff₀ hroot).mpr
  have hn := norm_nonneg (v : E)
  nlinarith [mul_nonneg hroot.le hn]

variable [I.Boundaryless] [T2Space (TangentBundle I M)]

/-- The actual squared distance formula holds uniformly over each fixed
metric tangent ball after sufficiently small square-root-time rescaling. -/
theorem eventually_scaled_exp_distance
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ v : TangentSpace I p, g.inner p v v ≤ R ^ 2 →
      (riemannianEDistOf g p (expMap g p (Real.sqrt τ • v))).toReal ^ 2 =
        τ * g.inner p v v := by
  have hrad := metricCoerciveExpRadius_pos g p
  have ht : Tendsto (fun τ : ℝ => Real.sqrt τ * R) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).mul_const R).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hrad)] with τ hτ hsmall v hv
  have hv0 : 0 ≤ g.inner p v v :=
    (mul_nonneg (metricCoerciveConst_pos g p).le (sq_nonneg ‖(v : E)‖)).trans
      (metricCoerciveConst_le g p (v : E))
  have hvR : Real.sqrt (g.inner p v v) ≤ R := (Real.sqrt_le_iff).mpr ⟨hR.le, hv⟩
  have hτ0 : 0 ≤ τ := le_of_lt hτ
  have hscaled : g.inner p (Real.sqrt τ • v) (Real.sqrt τ • v) = τ * g.inner p v v := by
    calc
      _ = (Real.sqrt τ) ^ 2 * g.inner p v v := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [Real.sq_sqrt hτ0]
  have hs : Real.sqrt (g.inner p (Real.sqrt τ • v) (Real.sqrt τ • v)) <
      metricCoerciveExpRadius g p := by
    rw [hscaled, Real.sqrt_mul hτ0]
    exact (mul_le_mul_of_nonneg_left hvR (Real.sqrt_nonneg _)).trans_lt hsmall
  rw [edist_exp_eq_radius_of_metric g p hs, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (by rw [hscaled]; exact mul_nonneg hτ0 hv0), hscaled]

end RicciFlow.Geometry.Exponential
