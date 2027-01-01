/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialSmoothOrigin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth conformal polar coordinate at the Bryant tip

For `b(r) = r A(r²)`, write `ρ(r) = r H(r²)`. Then
`(log H)′(s) = -dslope A 0 s / (2 A(s))`. The filled divided difference makes the
integrand smooth even at the tip. This implements the normalized integral in the
manuscript's section on conformal flattening and positive mass.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.Flattening

/-- Smooth integrand for the logarithmic scale in squared distance. -/
def logScaleSlope (A : ℝ → ℝ) (s : ℝ) : ℝ := -dslope A 0 s / (2 * A s)

/-- Logarithmic radial scale, normalized to vanish at the origin. -/
def logScale (A : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, logScaleSlope A t

/-- The positive Cartesian scaling multiplying a normal-coordinate vector. -/
def scale (A : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (logScale A s)

/-- Flattened radius as a function of geodesic distance. -/
def radius (A : ℝ → ℝ) (r : ℝ) : ℝ := r * scale A (r ^ 2)

/-- Conformal factor in squared distance. -/
def factor (A : ℝ → ℝ) (s : ℝ) : ℝ := scale A s / A s

/-- The change between squared geodesic and squared flat radii. -/
def radiusSq (A : ℝ → ℝ) (s : ℝ) : ℝ := s * scale A s ^ 2

variable {A : ℝ → ℝ}

/-- Derivative of the normalized integral on the full real line. -/
theorem hasDeriv_logScale (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) (s : ℝ) :
    HasDerivAt (logScale A) (logScaleSlope A s) s := by
  have hs : ContDiff ℝ ∞ (logScaleSlope A) :=
    (hA.dslope 0).neg.div (contDiff_const.mul hA) (fun t => mul_ne_zero (by norm_num) (hp t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
    hs.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt

/-- Smoothness through the tip in squared distance. -/
theorem smooth_logScale (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContDiff ℝ ∞ (logScale A) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDeriv_logScale hA hp s).differentiableAt, ?_⟩
  rw [show deriv (logScale A) = logScaleSlope A from
    funext fun s => (hasDeriv_logScale hA hp s).deriv]
  exact (hA.dslope 0).neg.div (contDiff_const.mul hA)
    (fun t => mul_ne_zero (by norm_num) (hp t).ne')

/-- The Cartesian scale is smooth everywhere, including zero. -/
theorem smooth_scale (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContDiff ℝ ∞ (scale A) := (smooth_logScale hA hp).exp

/-- Positivity for the normal-coordinate scaling. -/
theorem scale_pos (A : ℝ → ℝ) (s : ℝ) : 0 < scale A s := Real.exp_pos _

@[simp] theorem scale_zero (A : ℝ → ℝ) : scale A 0 = 1 := by simp [scale, logScale]

@[simp] theorem radius_zero (A : ℝ → ℝ) : radius A 0 = 0 := by simp [radius]

@[simp] theorem radiusSq_zero (A : ℝ → ℝ) : radiusSq A 0 = 0 := by simp [radiusSq]

/-- Positive factor at every physical radius. -/
theorem factor_pos (hp : ∀ t, 0 < A t) (s : ℝ) : 0 < factor A s :=
  div_pos (scale_pos A s) (hp s)

theorem smooth_factor (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContDiff ℝ ∞ (factor A) := (smooth_scale hA hp).div hA (fun s => (hp s).ne')

/-- The scalar differential equation obeyed by the Cartesian scale. -/
theorem hasDeriv_scale (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) (s : ℝ) :
    HasDerivAt (scale A) (scale A s * logScaleSlope A s) s := (hasDeriv_logScale hA hp s).exp

/-- The radial eigenvalue of the differential of the flattening map. -/
theorem radial_eigenvalue (h0 : A 0 = 1) (hp : ∀ t, 0 < A t) (s : ℝ) :
    scale A s + 2 * s * (scale A s * logScaleSlope A s) = factor A s := by
  have hh := sub_smul_dslope A 0 s
  simp only [sub_zero, smul_eq_mul, h0] at hh
  dsimp [logScaleSlope, factor]
  field_simp [(hp s).ne']
  linear_combination -scale A s * hh

/-- The flattened radial distance increases at a rate equal to the conformal factor. -/
theorem hasDeriv_radius (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t) (r : ℝ) :
    HasDerivAt (radius A) (factor A (r ^ 2)) r := by
  apply ((hasDerivAt_id r).mul
    ((hasDeriv_scale hA hp _).comp r ((hasDerivAt_id r).pow 2))).congr_deriv
  rw [← radial_eigenvalue h0 hp (r ^ 2)]
  dsimp
  ring

/-- The squared-radius map is smooth with positive first derivative, even at its tip. -/
theorem hasDeriv_radiusSq (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t) (s : ℝ) :
    HasDerivAt (radiusSq A) (scale A s * factor A s) s := by
  apply ((hasDerivAt_id s).mul ((hasDeriv_scale hA hp s).pow 2)).congr_deriv
  rw [← radial_eigenvalue h0 hp]
  dsimp
  ring

/-- Ratios of flat to geodesic radius approach the tip normalization one. -/
theorem radius_div_at_zero (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    Tendsto (fun r => radius A r / r) (𝓝[>] 0) (𝓝 1) := by
  have hh := ((smooth_scale hA hp).continuous.comp (continuous_id.pow 2)).continuousAt (x := 0)
  have hl : Tendsto (fun r => scale A (r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousAt, Function.comp_def] using hh.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp [radius]
  field_simp [ne_of_gt (show 0 < r from hr)]

/-- On positive distance, `(log ρ)′ = 1/b` exactly. -/
theorem hasDeriv_log_radius (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => Real.log (radius A x)) (1 / (r * A (r ^ 2))) r := by
  apply ((hasDeriv_radius hA h0 hp r).log (mul_pos hr (scale_pos _ _)).ne').congr_deriv
  dsimp [factor, radius]
  field_simp [(scale_pos A _).ne', hr.ne', (hp _).ne']

/-- The squared flattening coordinate is strictly increasing even on the smooth extension. -/
theorem strictMono_radiusSq (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t) :
    StrictMono (radiusSq A) := strictMono_of_deriv_pos fun s =>
  (hasDeriv_radiusSq hA h0 hp s).deriv.symm ▸ mul_pos (scale_pos _ _) (factor_pos hp _)

end BryantBlueprint.Flattening
