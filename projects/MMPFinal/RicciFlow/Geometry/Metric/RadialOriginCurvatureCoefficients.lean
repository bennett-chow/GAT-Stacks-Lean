/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialSmoothOrigin

/-! # Smooth coefficients for the actual radial curvature calculation

These are covariant Riemann-tensor coefficients relative to the ambient inner
product, not sectional curvatures. Two canonical divided differences remove
the apparent singularities at squared radius zero. No soliton ODE is assumed.
-/

noncomputable section
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Riemannian

/-- Warping function obtained from a squared-radius profile. -/
def radialProfileWarping (A : ℝ → ℝ) (r : ℝ) : ℝ := r * A (r ^ 2)

/-- The radial derivative of the warping function, expressed in squared radius. -/
def radialProfileSlope (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  A s + 2 * s * deriv A s

theorem contDiff_radialProfileSlope {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialProfileSlope A) :=
  hA.add ((contDiff_const.mul contDiff_id).mul (hA.deriv' (n := ∞)))

theorem deriv_radialProfileWarping {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (r : ℝ) :
    deriv (radialProfileWarping A) r = radialProfileSlope A (r ^ 2) := by
  have hd := (hasDerivAt_id r).mul
    ((hA.differentiable (by simp) (r ^ 2)).hasDerivAt.comp r ((hasDerivAt_id r).pow 2))
  change deriv (id * A ∘ (id ^ 2)) r = _
  rw [hd.deriv]
  simp only [radialProfileSlope, Function.comp_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_one, one_mul]
  ring

theorem deriv_radialProfileSlope {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (s : ℝ) :
    deriv (radialProfileSlope A) s = 3 * deriv A s + 2 * s * deriv (deriv A) s := by
  have h1 := (hA.differentiable (by simp) s).hasDerivAt
  have h2 := ((hA.deriv' (n := ∞)).differentiable (by simp) s).hasDerivAt
  have hd := (h1.add (((hasDerivAt_const s (2 : ℝ)).mul (hasDerivAt_id s)).mul h2)).deriv
  change deriv (A + ((fun _ : ℝ => (2 : ℝ)) * id) * deriv A) s = _
  rw [hd]
  simp only [Pi.mul_apply, id_eq, zero_mul, mul_one, zero_add]
  ring

theorem deriv_deriv_radialProfileWarping {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (r : ℝ) :
    deriv (deriv (radialProfileWarping A)) r =
      r * (6 * deriv A (r ^ 2) + 4 * r ^ 2 * deriv (deriv A) (r ^ 2)) := by
  have hd := ((contDiff_radialProfileSlope hA).differentiable (by simp) (r ^ 2)).hasDerivAt.comp
    r ((hasDerivAt_id r).pow 2)
  have heq : deriv (radialProfileWarping A) = fun t => radialProfileSlope A (t ^ 2) :=
    funext (deriv_radialProfileWarping hA)
  rw [heq]
  change deriv (radialProfileSlope A ∘ (id ^ 2)) r = _
  rw [hd.deriv, deriv_radialProfileSlope hA]
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

/-- Radial Cartesian covariant curvature coefficient. Away from zero, divide
by `A s ^ 2` to obtain the radial sectional curvature. -/
def radialOriginRadialRmCoeff (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  -A s * (6 * deriv A s + 4 * s * deriv (deriv A) s)

/-- Tangential Cartesian covariant curvature coefficient, smoothly filled at
zero. Away from zero, its sectional counterpart is divided by `A s ^ 4`. -/
def radialOriginTangentialRmCoeff (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  A s ^ 2 * radialOriginQuotient (radialProfileSlope A) s

/-- Smooth divided difference of the radial and tangential Cartesian
curvature coefficients, which agree at zero for a normalized smooth profile. -/
def radialOriginMixedRmCoeff (A : ℝ → ℝ) : ℝ → ℝ :=
  dslope (fun s => radialOriginRadialRmCoeff A s - radialOriginTangentialRmCoeff A s) 0

theorem contDiff_radialOriginRadialRmCoeff {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginRadialRmCoeff A) := by
  have h1 := hA.deriv' (n := ∞)
  have h2 := h1.deriv' (n := ∞)
  exact hA.neg.mul ((contDiff_const.mul h1).add
    ((contDiff_const.mul contDiff_id).mul h2))

theorem contDiff_radialOriginTangentialRmCoeff {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginTangentialRmCoeff A) :=
  (hA.pow 2).mul (contDiff_radialOriginQuotient (contDiff_radialProfileSlope hA))

theorem contDiff_radialOriginMixedRmCoeff {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginMixedRmCoeff A) :=
  ((contDiff_radialOriginRadialRmCoeff hA).sub
    (contDiff_radialOriginTangentialRmCoeff hA)).dslope 0

theorem radialOriginRadialRmCoeff_zero {A : ℝ → ℝ} (h0 : A 0 = 1) :
    radialOriginRadialRmCoeff A 0 = -6 * deriv A 0 := by
  simp [radialOriginRadialRmCoeff, h0]

theorem radialOriginTangentialRmCoeff_zero {A : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) :
    radialOriginTangentialRmCoeff A 0 = -6 * deriv A 0 := by
  have hC : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  rw [radialOriginTangentialRmCoeff, h0, one_pow, one_mul,
    radialOriginQuotient_zero ((contDiff_radialProfileSlope hA).differentiable (by simp) 0) hC,
    deriv_radialProfileSlope hA]
  ring

theorem mul_radialOriginMixedRmCoeff {A : ℝ → ℝ}
    (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (s : ℝ) :
    s * radialOriginMixedRmCoeff A s =
      radialOriginRadialRmCoeff A s - radialOriginTangentialRmCoeff A s := by
  have h := sub_smul_dslope
    (fun t => radialOriginRadialRmCoeff A t - radialOriginTangentialRmCoeff A t) 0 s
  simpa only [radialOriginMixedRmCoeff, sub_zero, smul_eq_mul,
    radialOriginRadialRmCoeff_zero h0, radialOriginTangentialRmCoeff_zero hA h0,
    sub_self, sub_zero] using h

end DifferentialGeometry.Geometry.Riemannian
