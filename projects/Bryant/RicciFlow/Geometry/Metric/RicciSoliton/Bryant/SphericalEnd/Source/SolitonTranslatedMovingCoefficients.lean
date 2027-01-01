/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedCrossTerm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling

/-! # Angular, mixed, and axial coefficients at moving physical times -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

/-- Hamilton's identity for the fixed physical generator in moving canonical metrics. -/
theorem canonical_generator_energy {c : ℝ} (he : ∀ x, metricScalarAt g x +
    g.inner x (gradFun g f x) (gradFun g f x) = c) (t : ℝ) (x : M) :
    metricScalarAt (G t) x + (G t).inner x (gradFun g f x) (gradFun g f x) = c := by
  rw [← localPullMetric_action g f hc hsol t,metricScalarAt_localPull,
    localPullMetric_inner,map_gradient]
  exact he (Φ t x)

/-- The squared axial speed at a rescaled time differs from one by a second-order
error in the dilation. The Hamilton energy is α² in the original physical units. -/
theorem canonical_unit_speed_error {α d : ℝ} (hα : 0 < α) (hd : 0 < d) {C t : ℝ} (x : M)
    (he : ∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = α ^ 2)
    (hRm : curvDerivNorm 0 (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))) x ≤ C) :
    |(G (t / d ^ 2)).inner x (gradFun g f x) (gradFun g f x) / α ^ 2 - 1| ≤
      d ^ 2 * ((Module.finrank ℝ E : ℝ)^2 * C / α ^ 2) := by
  have h := canonical_generator_energy g f hc hsol he (t/d^2) x
  have hR := (original_trace_bounds_of_scaled_curvature (G (t/d^2)) hd x hRm).1
  have ha : (G (t / d ^ 2)).inner x (gradFun g f x) (gradFun g f x) / α ^ 2 - 1 =
      -(metricScalarAt (G (t/d^2)) x / α^2) := by
    field_simp
    linarith only [h]
  rw [ha,abs_neg,abs_div,abs_of_pos (sq_pos_of_pos hα)]
  exact (div_le_div_of_nonneg_right hR (sq_nonneg α)).trans_eq (by ring)

/-- At every rescaled time in the buffer, the mixed metric coefficient is
small relative to the true angular norm at that very time. The prefactor is
independent of the physical dilation, the point and the angular vector. -/
theorem canonical_mixed_error {d : ℝ} (hd : 0 < d) {T C₀ C₁ : ℝ} (hT : 0 ≤ T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (x : M) (w : TangentSpace I x)
    (hort : g.inner x (gradFun g f x) w = 0)
    (hRm₀ : ∀ t ∈ Icc (-T) T, curvDerivNorm 0
      (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))) x ≤ C₀)
    (hRm₁ : ∀ t ∈ Icc (-T) T, curvDerivNorm 1
      (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))) x ≤ C₁)
    {u : ℝ} (hu : u ∈ Icc (-T) T) :
    let H := scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (u / d ^ 2))
    |d * (G (u / d ^ 2)).inner x (gradFun g f x) w| ≤
      d * ((Module.finrank ℝ E : ℝ)^3 * C₁ *
        Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E : ℝ) * C₀) * (2*T))) * T) *
        Real.sqrt (H.inner x w w) := by
  let N := (Module.finrank ℝ E : ℝ)
  let G' := fun t => scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))
  let A := Real.exp (2*(N*C₀)*(2*T))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hW (t : ℝ) (ht : t ∈ Icc (-T) T) : Real.sqrt ((G' t).inner x w w) ≤
      Real.sqrt A * Real.sqrt ((G' u).inner x w w) := by
    have hdist := scaled_worldline_distortion g f hc hsol hd x hRm₀ ht hu w
    have hgap : |t-u| ≤ 2*T := abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩
    have hfac : Real.exp (2*(N*C₀)*|t-u|) ≤ A := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num) (mul_nonneg hN hC₀)))
    rw [← Real.sqrt_mul hA]
    exact Real.sqrt_le_sqrt (hdist.trans (mul_le_mul_of_nonneg_right hfac
      (metric_inner_self_nonneg ..)))
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT,hT⟩
  have hh := scaled_mixed_change g f hc hsol hd hC₁ x w hRm₁ hW hzero hu
  simp only [zero_div,canonicalMetricFamily_zero,hort,mul_zero,sub_zero] at hh
  have hcoef : 0 ≤ d * (N^3*C₁*(Real.sqrt A*Real.sqrt ((G' u).inner x w w))) :=
    mul_nonneg hd.le (mul_nonneg (mul_nonneg (pow_nonneg hN _) hC₁)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact hh.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hu) hcoef).trans_eq (by ring))

end BryantBlueprint.SteadyTranslation
