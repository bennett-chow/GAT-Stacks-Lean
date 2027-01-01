/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolicBound
import RicciFlow.Geometry.Curvature.Metric.ScalarGradientBound
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities

/-! # Persistence of axial orthogonality on the whole rescaled time interval -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle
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

/-- The time slice in the fixed canonical labels is the pullback by the physical action. -/
theorem localPullMetric_action (t : ℝ) : localPullMetric g (Φ t) (Φ t).isLocalDiffeomorph =
    G t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  simpa only [canonicalMetricFamily_zero,add_zero] using pullback_canonical g f hc hsol 0 t x v w

/-- The generator component of Ricci on the actual canonical worldline is controlled
by the first covariant curvature derivative, uniformly in canonical time. -/
theorem canonical_radial_ricci_le (t : ℝ) (x : M) (w : TangentSpace I x) :
    |(-2 : ℝ) * ricciTensor (G t) x (gradFun g f x) w| ≤
      (Module.finrank ℝ E : ℝ)^3 * curvDerivNorm 1 (G t) x *
        Real.sqrt ((G t).inner x w w) := by
  let y := Φ t x
  let v := mfderiv I I (Φ t) x w
  have h := scalar_gradient_inner_le_nablaRm g y v
  have hN : curvDerivNorm 1 g y = Real.sqrt (normSq0S g y 5
      (iterCov g 4 (metricRm04 g) 1 y)) := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [← hN] at h
  change |g.inner y (gradFun g (metricScalarAt g) y) v| ≤ _ at h
  rw [inner_gradFun] at h
  have hR := gradientRicciSoliton_differential_scalar hsol y v
  rw [differential1FormFun_apply_eq_mvfderiv] at hR
  change (mfderiv I 𝓘(ℝ) (metricScalarAt g) y v : ℝ) = 2 * ricciTensor g y (gradFun g f y) v at hR
  rw [hR] at h
  rw [← localPullMetric_action g f hc hsol t,ricciTensor_localPullMetric,
    curvDerivNorm_localPullMetric,localPullMetric_inner,map_gradient,neg_mul,abs_neg]
  exact h

/-- The scaled mixed coefficient varies by O(d) over any fixed rescaled time
interval. Only the first curvature derivative and the scaled length of the angular
vector occur in the bound. No limit for the time-dependent angular gauges is used. -/
theorem scaled_mixed_change {d : ℝ} (hd : 0 < d) {a b C V : ℝ} (hC : 0 ≤ C)
    (x : M) (w : TangentSpace I x)
    (hRm : ∀ t ∈ Icc a b, curvDerivNorm 1
      (scaleMetric (d ^ 2) (sq_pos_of_pos hd) (G (t / d ^ 2))) x ≤ C)
    (hW : ∀ t ∈ Icc a b, Real.sqrt ((scaleMetric (d ^ 2) (sq_pos_of_pos hd)
      (G (t / d ^ 2))).inner x w w) ≤ V)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    let F := fun t => d * (G (t / d ^ 2)).inner x (gradFun g f x) w
    |F v - F u| ≤ d * ((Module.finrank ℝ E : ℝ)^3 * C * V) * |v-u| := by
  let F := fun t => d * (G (t / d ^ 2)).inner x (gradFun g f x) w
  let D := fun t => d * (((-2 : ℝ) * ricciTensor (G (t / d ^ 2)) x (gradFun g f x) w) * (1/d^2))
  have hf (t : ℝ) : HasDerivAt F (D t) t := by
    have h := canonicalMetricFamily_ricciFlow g f 0 hc hsol
      (show t/d^2 ∈ canonicalTimeDomain 0 by simp [canonicalTimeDomain]) x (gradFun g f x) w
    exact (h.comp t ((hasDerivAt_id t).div_const (d^2))).const_mul d
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |D t| ≤ d*((Module.finrank ℝ E : ℝ)^3*C*V) := by
    let H := G (t / d ^ 2)
    have hr := hRm t ht
    rw [curvDerivNorm_scaleMetric,Real.sqrt_sq hd.le,pow_one] at hr
    have hr' := (div_le_iff₀ (mul_pos (sq_pos_of_pos hd) hd)).mp hr
    have hw := hW t ht
    rw [scaleMetric_inner,Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq hd.le] at hw
    have hrad := canonical_radial_ricci_le g f hc hsol (t/d^2) x w
    let N := (Module.finrank ℝ E : ℝ)^3
    have hn : 0 ≤ N := by positivity
    have hX : |(-2 : ℝ)*ricciTensor H x (gradFun g f x) w| ≤ (d^2)*(N*C*V) :=
      hrad.trans (calc
        _ ≤ N*(C*(d^2*d))*Real.sqrt (H.inner x w w) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hn) (Real.sqrt_nonneg _)
        _ = (d^2 * (N*C)) * (d * Real.sqrt (H.inner x w w)) := by ring
        _ ≤ (d^2)*(N*C*V) := (mul_le_mul_of_nonneg_left hw
          (mul_nonneg (sq_nonneg _) (mul_nonneg hn hC))).trans_eq (by ring))
    change |d * (((-2 : ℝ) * ricciTensor H x (gradFun g f x) w) * (1/d^2))| ≤ _
    rw [abs_mul,abs_of_pos hd,abs_mul,abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hd))]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [mul_one_div]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr (hX.trans_eq (mul_comm _ _))
  apply Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun t _ => (hf t).differentiableAt) _ (convex_Icc a b) hu hv
  intro t ht
  rw [(hf t).deriv,Real.norm_eq_abs]
  exact hb t ht

end BryantBlueprint.SteadyTranslation
