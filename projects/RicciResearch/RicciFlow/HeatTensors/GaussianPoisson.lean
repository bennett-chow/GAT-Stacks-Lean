/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.GaussianOperators

/-! # The Gaussian potential solves the actual weighted Poisson equation -/

noncomputable section
open Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry InnerProductSpace
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace RicciFlow.HeatTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The smooth logarithmic Gaussian weight, including the normalization constant. -/
def gaussianLogWeight (τ : ℝ≥0) (x : E) : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ :=
  ⟨fun y => -Real.log ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) +
    ‖y - x‖ ^ 2 / (4 * τ),
    (contDiff_const.add (((contDiff_norm_sq ℝ).comp
      (contDiff_id.sub contDiff_const)).div_const (4 * (τ : ℝ)))).contMDiff⟩

omit [FiniteDimensional ℝ E] in
/-- This weight is precisely minus the logarithm of the positive Gaussian density. -/
theorem gaussianLogWeight_eq_neg_log (τ : ℝ≥0) (hτ : 0 < τ) (x y : E) :
    gaussianLogWeight τ x y = -Real.log (gaussianHeatDensity τ x y) := by
  have hp : 0 < (4 * Real.pi * (τ : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  change -Real.log ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) +
    ‖y - x‖ ^ 2 / (4 * τ) = -Real.log (gaussianHeatDensity τ x y)
  rw [gaussianHeatDensity, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

omit [FiniteDimensional ℝ E] in
/-- Its exponential is the explicit density, with the same positive time scale. -/
theorem exp_neg_gaussianLogWeight (τ : ℝ≥0) (hτ : 0 < τ) (x y : E) :
    Real.exp (-gaussianLogWeight τ x y) = gaussianHeatDensity τ x y := by
  rw [gaussianLogWeight_eq_neg_log τ hτ, neg_neg, Real.exp_log]
  unfold gaussianHeatDensity
  positivity

omit [FiniteDimensional ℝ E] in
/-- The differential of the weight gives the Gaussian drift with factor `1/(2τ)`. -/
theorem gaussianLogWeight_fderiv (τ : ℝ≥0) (x y w : E) :
    fderiv ℝ (gaussianLogWeight τ x) y w = inner ℝ (y - x) w / (2 * τ) := by
  have hd := ((((hasFDerivAt_id y).sub_const x).norm_sq).mul_const
    (4 * (τ : ℝ))⁻¹).const_add
    (-Real.log ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)))
  simp only [id_eq] at hd
  change fderiv ℝ (fun z : E =>
    -Real.log ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) +
      ‖z - x‖ ^ 2 * (4 * (τ : ℝ))⁻¹) y w = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The drift vector is the actual gradient of minus the logarithmic density. -/
theorem gaussianLogWeight_gradient (τ : ℝ≥0) (x y : E) :
    gradFun euclideanMetric (gaussianLogWeight τ x) y = (2 * (τ : ℝ))⁻¹ • (y - x) := by
  change @Eq E _ ((2 * (τ : ℝ))⁻¹ • (y - x))
  apply ext_inner_right ℝ
  intro w
  have he := inner_gradFun euclideanMetric (gaussianLogWeight τ x) y w
  rw [mfderiv_eq_fderiv] at he
  change euclideanMetric.inner y (gradFun euclideanMetric (gaussianLogWeight τ x) y) w =
    fderiv ℝ (gaussianLogWeight τ x) y w at he
  rw [gaussianLogWeight_fderiv] at he
  calc
    _ = inner ℝ (y - x) w / (2 * τ) := he
    _ = _ := by rw [real_inner_smul_left]; ring

/-- The full Gaussian operator has the claimed positive Laplacian sign and drift. -/
theorem gaussian_weightedLaplacian_formula (τ : ℝ≥0) (x : E)
    (u : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (y : E) :
    positiveWeightedLaplacian euclideanMetric (gaussianLogWeight τ x) u y =
      -ΔG euclideanMetric u y +
        inner ℝ (y - x) (gradFun euclideanMetric u y : E) / (2 * τ) := by
  rw [positiveWeightedLaplacian, weightedLaplacian_apply, gaussianLogWeight_gradient]
  let z : E := gradFun euclideanMetric u y
  change -(ΔG euclideanMetric u y -
    inner ℝ ((2 * (τ : ℝ))⁻¹ • (y - x)) z) =
      -ΔG euclideanMetric u y + inner ℝ (y - x) z / (2 * τ)
  rw [real_inner_smul_left]
  ring

/-- The centered linear potential solves the genuine nonnegative weighted Laplace equation. -/
theorem gaussianPotential_weightedPoisson (τ : ℝ≥0) (x v y : E) :
    positiveWeightedLaplacian euclideanMetric (gaussianLogWeight τ x)
      (gaussianPotentialSmooth x v) y = gaussianScore τ x v y := by
  rw [positiveWeightedLaplacian, weightedLaplacian_apply, gaussianPotential_laplacian_zero]
  change -(0 - euclideanMetric.inner y (gradFun euclideanMetric (gaussianLogWeight τ x) y)
    (gradFun euclideanMetric (gaussianPotential x v) y)) = _
  rw [gaussianLogWeight_gradient, gaussianPotential_gradient]
  change -(0 - inner ℝ ((2 * (τ : ℝ))⁻¹ • (y - x)) v) = gaussianScore τ x v y
  rw [real_inner_smul_left, real_inner_comm v (y - x)]
  simp only [gaussianScore, gaussianPotential]
  ring

end RicciFlow.HeatTensors
