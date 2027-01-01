/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyCharacteristic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Uniform Gaussian characteristic functions of rescaled steady heights -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd

/-- Taking the direction of a complex error turns all real projection
bounds into a complex norm estimate with the same constant. -/
theorem norm_integral_phase_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (h : X → ℝ) (hm : Measurable h) {c b : ℝ}
    (hh : ∀ d : ℝ, (∫ x, Real.cos (h x + d) ∂μ) ≤ c * Real.cos d + b) :
    ‖(∫ x, Complex.exp ((h x : ℂ) * Complex.I) ∂μ) - (c : ℂ)‖ ≤ b := by
  let F := fun x : X => Complex.exp ((h x : ℂ) * Complex.I)
  let z := (∫ x, F x ∂μ) - (c:ℂ)
  have hmF : Measurable F := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hm).mul_const Complex.I)
  have hf : Integrable F μ := Integrable.of_bound hmF.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (h x)).le)
  have hc : Integrable (fun x => Real.cos (h x)) μ := Integrable.of_bound
    (Real.continuous_cos.measurable.comp hm).aestronglyMeasurable 1
    (Eventually.of_forall fun x => Real.abs_cos_le_one _)
  have hs : Integrable (fun x => Real.sin (h x)) μ := Integrable.of_bound
    (Real.continuous_sin.measurable.comp hm).aestronglyMeasurable 1
    (Eventually.of_forall fun x => Real.abs_sin_le_one _)
  have hRe : z.re = (∫ y, Real.cos (h y) ∂μ)-c := by
    change (∫ y, F y ∂μ).re-(c:ℂ).re = _
    rw [Complex.ofReal_re,← show (∫ y, (F y).re ∂μ) = (∫ y, F y ∂μ).re from integral_re hf]
    simp only [F,Complex.exp_ofReal_mul_I_re]
  have hIm : z.im = ∫ y, Real.sin (h y) ∂μ := by
    change (∫ y, F y ∂μ).im-(c:ℂ).im = _
    rw [Complex.ofReal_im,sub_zero,← show (∫ y, (F y).im ∂μ) = (∫ y, F y ∂μ).im from integral_im hf]
    simp only [F,Complex.exp_ofReal_mul_I_im]
  have hdir := hh (-z.arg)
  simp_rw [Real.cos_add,Real.cos_neg,Real.sin_neg] at hdir
  rw [integral_sub (hc.mul_const _) (hs.mul_const _),integral_mul_const,integral_mul_const] at hdir
  have hproj : z.re * Real.cos z.arg + z.im * Real.sin z.arg ≤ b := by
    rw [hRe,hIm]
    linarith only [hdir]
  calc
    ‖z‖ = ‖z‖ * ((Real.sin z.arg)^2 + (Real.cos z.arg)^2) := by
      rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = z.re * Real.cos z.arg + z.im * Real.sin z.arg := by
      rw [← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]
      ring
    _ ≤ b := hproj

local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- For every original kernel row the centered potential increment has
a characteristic function within the explicit scalar error of a centered
Gaussian of variance twice the Hamilton energy times the elapsed time. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.norm_gaussian_height_increment_le
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) (a : ℝ) :
    let τ := (t : ℝ) - s
    ‖(∫ y, Complex.exp ((a * (f y - f q - E*τ) : ℝ) * Complex.I)
        ∂(backwardProbabilityIn e t q s : Measure M)) - (Real.exp (-(a^2)*E*τ) : ℂ)‖ ≤
       2*a^2*Real.log (1 + τ/2*metricScalarAt g q) := by
  let τ := (t : ℝ) - s
  let h := fun y : M => a * (f y - f q - E*τ)
  apply norm_integral_phase_sub_le (backwardProbabilityIn e t q s : Measure M) h
    (measurable_const.mul ((f.contMDiff.continuous.measurable.sub_const _).sub_const _))
  intro ξ
  have H := S.integral_cos_potential_le he hE t s q a (ξ-a*(f q+E*τ))
  have hi (y : M) : a*f y + (ξ-a*(f q+E*τ)) = h y + ξ := by dsimp only [h]; ring
  have hc : a*f q + (ξ-a*(f q+E*τ)+a*E*τ) = ξ := by ring
  change (∫ y, Real.cos (a*f y+(ξ-a*(f q+E*τ))) ∂(backwardProbabilityIn e t q s : Measure M)) ≤
    Real.exp (-(a^2)*E*τ) * Real.cos (a*f q+(ξ-a*(f q+E*τ)+a*E*τ)) + _ at H
  simpa only [hi,hc] using H

end BryantBlueprint.SphericalEnd
