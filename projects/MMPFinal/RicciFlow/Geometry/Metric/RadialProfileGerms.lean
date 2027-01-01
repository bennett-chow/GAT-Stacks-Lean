/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.DSlope.Germ
import RicciFlow.Geometry.Metric.RadialOriginHessian

/-! # Locality of the smooth radial tensor coefficients

The filled coefficients use the germ at zero as well as the germ at the
attained squared radius. Arbitrary extensions away from both are irrelevant.
-/

open Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Riemannian

/-- The warping derivative coefficient respects equality of profile germs. -/
theorem radialProfileSlope_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (hs : A =ᶠ[𝓝 s] C) : radialProfileSlope A =ᶠ[𝓝 s] radialProfileSlope C := by
  filter_upwards [hs, hs.deriv] with t ht hd
  simp only [radialProfileSlope, ht, hd]

/-- Filled radial Gram coefficients use only the germs at zero and the argument. -/
theorem radialOriginQuotient_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (h0 : A =ᶠ[𝓝 0] C) (hs : A =ᶠ[𝓝 s] C) :
    radialOriginQuotient A =ᶠ[𝓝 s] radialOriginQuotient C := by
  have hz : (fun t => 1 - A t ^ 2) =ᶠ[𝓝 0] (fun t => 1 - C t ^ 2) :=
    h0.mono fun t ht => by simp only [ht]
  have ht : (fun t => 1 - A t ^ 2) =ᶠ[𝓝 s] (fun t => 1 - C t ^ 2) :=
    hs.mono fun t ht => by simp only [ht]
  exact hz.dslope ht

/-- The radial curvature coefficient respects equality of actual derivative germs. -/
theorem radialOriginRadialRmCoeff_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (hs : A =ᶠ[𝓝 s] C) :
    radialOriginRadialRmCoeff A =ᶠ[𝓝 s] radialOriginRadialRmCoeff C := by
  filter_upwards [hs, hs.deriv, hs.deriv.deriv] with t ht hd hdd
  simp only [radialOriginRadialRmCoeff, ht, hd, hdd]

/-- The tangential curvature coefficient uses only the two profile germs. -/
theorem radialOriginTangentialRmCoeff_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (h0 : A =ᶠ[𝓝 0] C) (hs : A =ᶠ[𝓝 s] C) :
    radialOriginTangentialRmCoeff A =ᶠ[𝓝 s] radialOriginTangentialRmCoeff C := by
  have hq := radialOriginQuotient_germ_congr
    (radialProfileSlope_germ_congr h0) (radialProfileSlope_germ_congr hs)
  filter_upwards [hs, hq] with t ht hqt
  simp only [radialOriginTangentialRmCoeff, ht, hqt]

/-- The second filled curvature quotient uses only the two profile germs. -/
theorem radialOriginMixedRmCoeff_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (h0 : A =ᶠ[𝓝 0] C) (hs : A =ᶠ[𝓝 s] C) :
    radialOriginMixedRmCoeff A =ᶠ[𝓝 s] radialOriginMixedRmCoeff C := by
  exact ((radialOriginRadialRmCoeff_germ_congr h0).sub
    (radialOriginTangentialRmCoeff_germ_congr h0 h0)).dslope
    ((radialOriginRadialRmCoeff_germ_congr hs).sub
      (radialOriginTangentialRmCoeff_germ_congr h0 hs))

/-- The filled connection correction uses only the two profile germs. -/
theorem radialOriginConnectionCoeff_germ_congr {A C : ℝ → ℝ} {s : ℝ}
    (h0 : A =ᶠ[𝓝 0] C) (hs : A =ᶠ[𝓝 s] C) :
    radialOriginConnectionCoeff A =ᶠ[𝓝 s] radialOriginConnectionCoeff C := by
  have hz : (fun t => 1 - A t * radialProfileSlope A t) =ᶠ[𝓝 0]
      (fun t => 1 - C t * radialProfileSlope C t) := by
    filter_upwards [h0, radialProfileSlope_germ_congr h0] with t ht hc
    rw [ht, hc]
  have ht : (fun t => 1 - A t * radialProfileSlope A t) =ᶠ[𝓝 s]
      (fun t => 1 - C t * radialProfileSlope C t) := by
    filter_upwards [hs, radialProfileSlope_germ_congr hs] with t ht hc
    rw [ht, hc]
  exact hz.dslope ht

/-- The actual derivative of the profile slope uses only local C2 regularity. -/
theorem hasDerivAt_radialProfileSlope {A : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) :
    HasDerivAt (radialProfileSlope A) (3 * deriv A s + 2 * s * deriv (deriv A) s) s := by
  have h1 := (hA.differentiableAt (by norm_num)).hasDerivAt
  have h2 := ((hA.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hd := h1.add (((hasDerivAt_const s (2 : ℝ)).mul (hasDerivAt_id s)).mul h2)
  change HasDerivAt (radialProfileSlope A)
    (deriv A s + ((0 * s + 2 * 1) * deriv A s + 2 * s * deriv (deriv A) s)) s at hd
  convert hd using 1
  ring

/-- The actual derivative at the origin is three times the profile derivative. -/
theorem hasDerivAt_radialProfileSlope_zero {A : ℝ → ℝ}
    (hA : ContDiffAt ℝ 2 A 0) :
    HasDerivAt (radialProfileSlope A) (3 * deriv A 0) 0 := by
  simpa using hasDerivAt_radialProfileSlope hA

/-- The two curvature coefficients agree at zero under only local C2 regularity. -/
theorem radialOriginTangentialRmCoeff_zero_of_contDiffAt {A : ℝ → ℝ}
    (hA : ContDiffAt ℝ 2 A 0) (h0 : A 0 = 1) :
    radialOriginTangentialRmCoeff A 0 = -6 * deriv A 0 := by
  have hC : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  have hd := hasDerivAt_radialProfileSlope_zero hA
  rw [radialOriginTangentialRmCoeff, h0, one_pow, one_mul,
    radialOriginQuotient_zero hd.differentiableAt hC, hd.deriv]
  ring

/-- The filled mixed quotient identity requires only local C2 data at its base. -/
theorem mul_radialOriginMixedRmCoeff_of_contDiffAt {A : ℝ → ℝ}
    (hA : ContDiffAt ℝ 2 A 0) (h0 : A 0 = 1) (s : ℝ) :
    s * radialOriginMixedRmCoeff A s =
      radialOriginRadialRmCoeff A s - radialOriginTangentialRmCoeff A s := by
  have h := sub_smul_dslope
    (fun t => radialOriginRadialRmCoeff A t - radialOriginTangentialRmCoeff A t) 0 s
  simpa only [radialOriginMixedRmCoeff, sub_zero, smul_eq_mul,
    radialOriginRadialRmCoeff_zero h0, radialOriginTangentialRmCoeff_zero_of_contDiffAt hA h0,
    sub_self, sub_zero] using h

end DifferentialGeometry.Geometry.Riemannian
