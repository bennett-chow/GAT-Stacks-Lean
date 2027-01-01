/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.ConformalPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The King–Rosenau sphere in product coordinates

`T = -t > 0` is the time remaining until extinction. On the covering coordinate
plane of the cylinder the metric is `u (dx² + dθ²)`, with angle period `4π`.
We differentiate the actual coefficient, compute the metric's Gaussian curvature,
and check Ricci flow at fixed `x`. The polar charts compactify the cylinder in
the accompanying geometric proof.
-/

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open scoped ContDiff Topology Manifold

namespace RicciFlow.KingRosenau

/-- Coefficient of `dx² + dθ²` in backward time. -/
noncomputable def coefficient (x T : ℝ) : ℝ := Real.sinh T / (Real.cosh x + Real.cosh T)

private theorem den_pos (x T : ℝ) : 0 < Real.cosh x + Real.cosh T :=
  add_pos (Real.cosh_pos _) (Real.cosh_pos _)

private theorem coefficient_pos (x : ℝ) {T : ℝ} (hT : 0 < T) : 0 < coefficient x T :=
  div_pos (Real.sinh_pos_iff.mpr hT) (den_pos x T)

private theorem spatial_log_deriv (x : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun y => Real.log (coefficient y T))
      (-Real.sinh x / (Real.cosh x + Real.cosh T)) x := by
  have hd := ((hasDerivAt_const x (Real.sinh T)).div
    ((Real.hasDerivAt_cosh x).add_const (Real.cosh T)) (den_pos x T).ne').log
    (coefficient_pos x hT).ne'
  convert hd using 1
  · rfl
  dsimp only [Pi.div_apply, Pi.neg_apply] at *
  field_simp [(den_pos x T).ne', (Real.sinh_pos_iff.mpr hT).ne']
  ring

private theorem spatial_log_second (x T : ℝ) :
    HasDerivAt (fun y => -Real.sinh y / (Real.cosh y + Real.cosh T))
      (-(1 + Real.cosh x * Real.cosh T) / (Real.cosh x + Real.cosh T)^2) x := by
  convert (Real.hasDerivAt_sinh x).neg.div ((Real.hasDerivAt_cosh x).add_const (Real.cosh T))
    (den_pos x T).ne' using 1
  field_simp [(den_pos x T).ne']
  simp only [Pi.neg_apply]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

private theorem backward_deriv (x T : ℝ) : HasDerivAt (coefficient x)
    ((1 + Real.cosh x * Real.cosh T) / (Real.cosh x + Real.cosh T)^2) T := by
  convert (Real.hasDerivAt_sinh T).div ((Real.hasDerivAt_cosh T).const_add (Real.cosh x))
    (den_pos x T).ne' using 1
  · rfl
  field_simp [(den_pos x T).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq T]

/-- In ordinary time at fixed cylinder coordinates, `∂ₜ u = ∂ₓ² log u`. -/
theorem logarithmic_diffusion (x : ℝ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s => coefficient x (-s))
      (deriv (deriv (fun y => Real.log (coefficient y (-t)))) x) t := by
  have hT : 0 < -t := neg_pos.mpr ht
  rw [show deriv (fun y => Real.log (coefficient y (-t))) =
    (fun y => -Real.sinh y / (Real.cosh y + Real.cosh (-t))) from
      funext fun y => (spatial_log_deriv y hT).deriv, (spatial_log_second x (-t)).deriv]
  convert (backward_deriv x (-t)).comp t (hasDerivAt_id t).neg using 1
  · rfl
  ring
-- End of logarithmic_diffusion

/-- Logarithm of the length factor on the cylinder's covering plane. -/
noncomputable def conformalExponent (T : ℝ) (z : ℂ) : ℝ := Real.log (coefficient z.re T) / 2

/-- Smoothness on the whole covering plane at each positive backward time. -/
theorem exponent_smooth {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (conformalExponent T) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => coefficient z.re T) :=
    contDiff_const.div ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).add contDiff_const)
      (fun z => (den_pos z.re T).ne')
  exact (hc.log fun z => (coefficient_pos z.re hT).ne').div_const _

private theorem lift_fderiv {f : ℝ → ℝ} {a : ℝ} (z v : ℂ) (h : HasDerivAt f a z.re) :
    fderiv ℝ (fun q : ℂ => f q.re) z v = a * v.re := by
  change fderiv ℝ (f ∘ Complex.re) z v = _
  rw [(h.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).fderiv]
  simp [mul_comm]

private theorem laplacian_exponent (x : ℂ) {T : ℝ} (hT : 0 < T) :
    Laplacian.laplacian (conformalExponent T) x =
      (-(1 + Real.cosh x.re * Real.cosh T) / (Real.cosh x.re + Real.cosh T)^2) / 2 := by
  let p (z : ℝ) := -Real.sinh z / (Real.cosh z + Real.cosh T)
  have h (z v : ℂ) : fderiv ℝ (conformalExponent T) z v = (p z.re / 2) * v.re :=
    lift_fderiv z v ((spatial_log_deriv z.re hT).div_const 2)
  have hd := DifferentialGeometry.Analysis.complexDivergence_gradient
    ((exponent_smooth hT).contDiffAt.of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) : ContDiffAt ℝ 2 (conformalExponent T) x)
  change fderiv ℝ (fun z => fderiv ℝ (conformalExponent T) z 1) x 1 +
    fderiv ℝ (fun z => fderiv ℝ (conformalExponent T) z Complex.I) x Complex.I = _ at hd
  simp_rw [h, Complex.one_re, Complex.I_re, mul_one, mul_zero] at hd
  rw [← hd]
  have hx := lift_fderiv x 1 ((spatial_log_second x.re T).div_const 2)
  change fderiv ℝ (fun z : ℂ => p z.re / 2) x 1 = _ at hx
  erw [hx, fderiv_const]
  simp

/-- The Gaussian curvature of the actual conformal metric at any point in the
cylinder's covering chart. Scalar curvature is twice this value. -/
theorem gaussian_curvature (x : ℂ) {T : ℝ} (hT : 0 < T) :
    planeGaussianCurvature (conformalEuclideanMetric (conformalExponent T) (exponent_smooth hT)) x =
      (1 + Real.cosh x.re * Real.cosh T) /
        (2 * Real.sinh T * (Real.cosh x.re + Real.cosh T)) := by
  rw [planeGaussianCurvature_conformal, laplacian_exponent x hT]
  rw [show -2 * conformalExponent T x = -Real.log (coefficient x.re T) by
    unfold conformalExponent; ring, Real.exp_neg, Real.exp_log (coefficient_pos x.re hT)]
  unfold coefficient
  field_simp [(den_pos x.re T).ne', (Real.sinh_pos_iff.mpr hT).ne']
-- End of gaussian_curvature

/-- The time derivative is `-2K u` for this metric and its actual curvature. -/
theorem coefficient_ricci_flow (x : ℂ) {t : ℝ} (ht : t < 0) :
    HasDerivAt (fun s => coefficient x.re (-s))
      (-2 * planeGaussianCurvature (conformalEuclideanMetric (conformalExponent (-t))
        (exponent_smooth (neg_pos.mpr ht))) x * coefficient x.re (-t)) t := by
  rw [gaussian_curvature x (neg_pos.mpr ht)]
  convert (backward_deriv x.re (-t)).comp t (hasDerivAt_id t).neg using 1
  · rfl
  unfold coefficient
  field_simp [(den_pos x.re (-t)).ne', (Real.sinh_pos_iff.mpr (neg_pos.mpr ht)).ne']
  ring_nf
  simp [Real.sinh_ne_zero.mpr ht.ne]
-- End of coefficient_ricci_flow

/-- The signed area latitude, written without inverse hyperbolic functions. -/
noncomputable def latitude (T x : ℝ) : ℝ :=
  (Real.log (Real.cosh ((T + x) / 2)) - Real.log (Real.cosh ((T - x) / 2))) / T

private theorem half_sum (T x : ℝ) :
    Real.cosh x + Real.cosh T = 2 * Real.cosh ((T + x)/2) * Real.cosh ((T - x)/2) := by
  let a := (T + x)/2
  let b := (T - x)/2
  change Real.cosh x + Real.cosh T = 2 * Real.cosh a * Real.cosh b
  conv_lhs => rw [show x = a - b by dsimp [a,b]; ring,
    show T = a + b by dsimp [a,b]; ring, Real.cosh_sub, Real.cosh_add]
  ring

/-- On each fixed slice, the signed area's coordinate derivative is `u/T`. -/
theorem latitude_jacobian (x : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (latitude T) (coefficient x T / T) x := by
  let a := (T + x)/2
  let b := (T - x)/2
  have ha := ((((hasDerivAt_id x).const_add T).div_const 2).cosh).log (Real.cosh_pos a).ne'
  have hb := ((((hasDerivAt_id x).const_sub T).div_const 2).cosh).log (Real.cosh_pos b).ne'
  convert (ha.sub hb).div_const T using 1
  · rfl
  change coefficient x T / T =
    ((Real.sinh a * (1/2)) / Real.cosh a - (Real.sinh b * (-1/2)) / Real.cosh b) / T
  unfold coefficient
  rw [half_sum T x]
  change Real.sinh T / (2 * Real.cosh a * Real.cosh b) / T = _
  rw [show Real.sinh T = Real.sinh a * Real.cosh b + Real.cosh a * Real.sinh b by
    rw [← Real.sinh_add, show a + b = T by dsimp [a,b]; ring]]
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne', hT.ne']
  ring
-- End of latitude_jacobian

/-- The actual tangent-area Jacobian on this fixed product chart is `u`. Its
normalized meridian integral between two arbitrary latitudes is their signed
latitude difference, in units of one turn in the new longitude. -/
theorem latitude_area {T : ℝ} (hT : 0 < T) (z : ℂ) (a b : ℝ) :
    tangentTwoJacobian (conformalEuclideanMetric (conformalExponent T) (exponent_smooth hT))
      (x := z) (1 : ℂ) Complex.I = coefficient z.re T ∧
    (∫ x in a..b, coefficient x T / T) = latitude T b - latitude T a := by
  constructor
  · rw [tangentTwoJacobian_conformalPlane]
    rw [show 2 * conformalExponent T z = Real.log (coefficient z.re T) by
      unfold conformalExponent; ring, Real.exp_log (coefficient_pos z.re hT)]
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => latitude_jacobian x hT)
    exact ((continuous_const.div (Real.continuous_cosh.add continuous_const)
      (fun x => (den_pos x T).ne')).div_const T).intervalIntegrable _ _
-- End of latitude_area

/-- Multiplying the metric curvature by `2T` gives its area-normalized profile
in the signed area latitude. This uses the actual curvature of the covering chart. -/
theorem curvature_in_latitude (z : ℂ) {T : ℝ} (hT : 0 < T) :
    (2*T) * planeGaussianCurvature
      (conformalEuclideanMetric (conformalExponent T) (exponent_smooth hT)) z =
      T * Real.cosh (T * latitude T z.re) / Real.sinh T := by
  let a := (T + z.re)/2
  let b := (T - z.re)/2
  have hcos : Real.cosh (T * latitude T z.re) =
      (Real.cosh a / Real.cosh b + Real.cosh b / Real.cosh a) / 2 := by
    have harg : T * latitude T z.re = Real.log (Real.cosh a) - Real.log (Real.cosh b) := by
      change T * ((Real.log (Real.cosh a) - Real.log (Real.cosh b))/T) = _
      field_simp
    rw [harg, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub,
      Real.exp_log (Real.cosh_pos a), Real.exp_log (Real.cosh_pos b)]
  have hn : 1 + Real.cosh z.re * Real.cosh T = Real.cosh a^2 + Real.cosh b^2 := by
    conv_lhs => rw [show z.re = a - b by dsimp [a,b]; ring,
      show T = a + b by dsimp [a,b]; ring, Real.cosh_sub, Real.cosh_add]
    calc
      _ = 1 + (Real.cosh a)^2 * (Real.cosh b)^2 - (Real.sinh a)^2 * (Real.sinh b)^2 := by ring
      _ = _ := by rw [Real.sinh_sq, Real.sinh_sq]; ring
  rw [gaussian_curvature z hT, hcos, hn, half_sum T z.re]
  change (2*T) * ((Real.cosh a^2 + Real.cosh b^2) /
    (2 * Real.sinh T * (2 * Real.cosh a * Real.cosh b))) = _
  field_simp [(Real.cosh_pos a).ne', (Real.cosh_pos b).ne', (Real.sinh_pos_iff.mpr hT).ne']
-- End of curvature_in_latitude

/-- The smooth extension of `sinh T / T`, using its derivative at zero. -/
noncomputable def sinhQuotient (T : ℝ) : ℝ := (dslope Complex.sinh 0 (T : ℂ)).re

private theorem sinhQuotient_smooth : ContDiff ℝ ∞ sinhQuotient := by
  have hd : Differentiable ℂ (dslope Complex.sinh 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sinh.differentiableOn)
  exact hd.contDiff.real_of_complex

private theorem sinhQuotient_zero : sinhQuotient 0 = 1 := by
  simp [sinhQuotient, dslope_same, Complex.deriv_sinh]

private theorem sinhQuotient_of_ne {T : ℝ} (hT : T ≠ 0) : sinhQuotient T = Real.sinh T / T := by
  rw [sinhQuotient, dslope_of_ne _ (by exact_mod_cast hT : (T : ℂ) ≠ 0),
    slope_def_field]
  simp [← Complex.ofReal_sinh, ← Complex.ofReal_div]

/-- The area-normalized coefficient in either fixed Cartesian polar chart, including time zero. -/
noncomputable def polarCoefficient (p : ℝ × ℂ) : ℝ :=
  let q := p.2.re^2 + p.2.im^2
  4 * sinhQuotient p.1 / (1 + 2 * q * Real.cosh p.1 + q^2)

/-- The exact normalized coefficient extends jointly smoothly in time and both
Cartesian coordinates. At every positive backward time it equals the Rosenau
polar coefficient, and at zero it equals the unit sphere's stereographic coefficient. -/
theorem round_extinction_in_chart : ContDiff ℝ ∞ polarCoefficient ∧
    (∀ {T : ℝ}, 0 < T → ∀ z : ℂ, polarCoefficient (T, z) =
      4 * (Real.sinh T / T) /
        (1 + 2 * (z.re^2 + z.im^2) * Real.cosh T + (z.re^2 + z.im^2)^2)) ∧
    (∀ z : ℂ, polarCoefficient (0, z) = 4 / (1 + z.re^2 + z.im^2)^2) := by
  let q (p : ℝ × ℂ) := p.2.re^2 + p.2.im^2
  have hq : ContDiff ℝ ∞ q := ((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2)
  refine ⟨?_, fun hT z => ?_, fun z => ?_⟩
  · exact (contDiff_const.mul (sinhQuotient_smooth.comp contDiff_fst)).div
      ((contDiff_const.add ((contDiff_const.mul hq).mul (Real.contDiff_cosh.comp contDiff_fst))).add
        (hq.pow 2)) (fun p => by dsimp [q]; positivity)
  · simp [polarCoefficient, sinhQuotient_of_ne hT.ne']
  · simp only [polarCoefficient, sinhQuotient_zero, mul_one, Real.cosh_zero]
    congr 1
    ring
-- End of round_extinction_in_chart

end RicciFlow.KingRosenau
