/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import RicciFlow.MeasureTheory.Integral.PowerInterpolationL1

/-! # Power norms of actual gradient pairing errors -/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- A gradient-pairing error is bounded in Lp by the average of the two
squared gradient L(2p) norms and the absolute reference constant. -/
theorem gradient_pairing_error_lpNorm_le
    (g : SmoothRiemannianMetric I M) {μ : Measure M} [IsProbabilityMeasure μ]
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    {p : ℝ} (hp : 1 ≤ p) (κ : ℝ) :
    lpNorm (fun x => g.inner x (gradientFun g u x) (gradientFun g v x) - κ)
      (ENNReal.ofReal p) μ ≤
      ((lpNorm (fun x => Real.sqrt (normGradSqFun g u x)) (ENNReal.ofReal (2 * p)) μ) ^ 2 +
        (lpNorm (fun x => Real.sqrt (normGradSqFun g v x)) (ENNReal.ofReal (2 * p)) μ) ^ 2) / 2 +
      |κ| := by
  let Q := normGradSqFun g u
  let P := normGradSqFun g v
  let B := fun x => (Q x + P x) / 2
  have hQ : Continuous Q := (normGradSqFun_contMDiff g hu).continuous
  have hP : Continuous P := (normGradSqFun_contMDiff g hv).continuous
  have hB : Continuous B := (hQ.add hP).div_const 2
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpe : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hm {f : M → ℝ} (hf : Continuous f) : MemLp f (ENNReal.ofReal p) μ :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) : ‖g.inner x (gradientFun g u x) (gradientFun g v x) - κ‖ ≤
      B x + |κ| := by
    have hq : 0 ≤ Q x := normGradSqFun_nonneg g u x
    have hp' : 0 ≤ P x := normGradSqFun_nonneg g v x
    have hc := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (gradientFun g u x) (gradientFun g v x)
    have hy := sq_nonneg (Real.sqrt (Q x) - Real.sqrt (P x))
    have heq := Real.sq_sqrt hq
    have hep := Real.sq_sqrt hp'
    have hi : |g.inner x (gradientFun g u x) (gradientFun g v x)| ≤ B x := by
      change |_| ≤ Real.sqrt (Q x) * Real.sqrt (P x) at hc
      dsimp only [B]
      nlinarith only [hc, hy, heq, hep]
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hi le_rfl)
  have hdom := lpNorm_mono_real (hm (hB.add continuous_const)) hpoint
  have hb := lpNorm_add_le (hm hB) (g := fun _ => |κ|) hpe
  have hbq : lpNorm B (ENNReal.ofReal p) μ ≤
      (lpNorm Q (ENNReal.ofReal p) μ + lpNorm P (ENNReal.ofReal p) μ) / 2 := by
    have he : B = (1 / 2 : ℝ) • (Q + P) := by
      funext x
      dsimp only [B, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [he, lpNorm_const_smul]
    norm_num
    have hh := lpNorm_add_le (hm hQ) (g := P) hpe
    linarith only [hh]
  have hc : lpNorm (fun _ : M => |κ|) (ENNReal.ofReal p) μ = |κ| := by
    simp only [lpNorm_const' (by positivity) ENNReal.ofReal_ne_top, probReal_univ,
      Real.one_rpow, mul_one, Real.norm_eq_abs, abs_abs]
  have hQi : lpNorm Q (ENNReal.ofReal p) μ =
      (lpNorm (fun x => Real.sqrt (Q x)) (ENNReal.ofReal (2 * p)) μ) ^ 2 := by
    have hh := lpNorm_sq_eq_sq_lpNorm_double (μ := μ) hQ.sqrt.aestronglyMeasurable hp0
    simpa only [Q, Real.sq_sqrt (normGradSqFun_nonneg g u _)] using hh
  have hPi : lpNorm P (ENNReal.ofReal p) μ =
      (lpNorm (fun x => Real.sqrt (P x)) (ENNReal.ofReal (2 * p)) μ) ^ 2 := by
    have hh := lpNorm_sq_eq_sq_lpNorm_double (μ := μ) hP.sqrt.aestronglyMeasurable hp0
    simpa only [P, Real.sq_sqrt (normGradSqFun_nonneg g v _)] using hh
  have hfinal := hdom.trans (hb.trans (add_le_add hbq (le_of_eq hc)))
  simpa only [hQi, hPi] using hfinal

end DifferentialGeometry.Geometry.Operator
