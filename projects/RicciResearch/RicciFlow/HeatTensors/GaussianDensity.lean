/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.GaussianPoisson
import RicciFlow.Probability.IsotropicGaussianDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Identification of the Gaussian heat density and its probability measure -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace DifferentialGeometry
open RicciFlow.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped RealInnerProductSpace ENNReal NNReal Manifold

namespace RicciFlow.HeatTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section BorelMeasure
variable [MeasurableSpace E] [BorelSpace E]

/-- The explicit positive-scale heat density is integrable against Lebesgue volume. -/
theorem gaussianHeatDensity_integrable (τ : ℝ≥0) (hτ : 0 < τ) (x : E) :
    Integrable (gaussianHeatDensity τ x) := by
  have hbase := integrable_exp_neg_mul_norm_sq (4 * (τ : ℝ))⁻¹ (by positivity) x
  have hi := hbase.const_mul ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  apply hi.congr
  filter_upwards [] with y
  unfold gaussianHeatDensity
  congr 2
  ring

/-- The characteristic function of the already constructed Gaussian heat measure. -/
theorem gaussianHeatMeasure_charFun (τ : ℝ≥0) (x w : E) :
    charFun (gaussianHeatMeasure τ x) w =
      Complex.exp (-(τ : ℂ) * (‖w‖ : ℂ) ^ 2) *
        Complex.exp ((inner ℝ x w : ℂ) * Complex.I) := by
  have hm : gaussianHeatMeasure τ x =
      ((stdGaussian E).map (fun z => Real.sqrt (2 * τ) • z)).map (x + ·) := by
    rw [gaussianHeatMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hm, charFun_map_const_add, charFun_map_smul, charFun_stdGaussian]
  congr 2
  have hn : ‖Real.sqrt (2 * (τ : ℝ)) • w‖ ^ 2 = 2 * τ * ‖w‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hnC : (‖Real.sqrt (2 * (τ : ℝ)) • w‖ : ℂ) ^ 2 =
      2 * τ * (‖w‖ : ℂ) ^ 2 := by exact_mod_cast hn
  rw [hnC]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density normalization cancels the full dimensional Gaussian integral. -/
private theorem gaussian_normalization_complex (τ : ℝ≥0) (hτ : 0 < τ) :
    (↑((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)) : ℂ) *
      (Real.pi / ((4 * (τ : ℝ))⁻¹ : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) = 1 := by
  have hp : 0 < 4 * Real.pi * (τ : ℝ) := by positivity
  have he : (Real.pi / ((4 * (τ : ℝ))⁻¹ : ℂ)) = ((4 * Real.pi * (τ : ℝ) : ℝ) : ℂ) := by
    push_cast
    simp only [div_inv_eq_mul]
    ring
  rw [he]
  have hn : ((Module.finrank ℝ E : ℂ) / 2) = ((Module.finrank ℝ E : ℝ) / 2 : ℝ) := by
    push_cast
    rfl
  rw [hn, ← Complex.ofReal_cpow hp.le, ← Complex.ofReal_mul]
  change Complex.ofReal _ = Complex.ofReal 1
  congr 1
  rw [← Real.rpow_add hp]
  have hz : -(Module.finrank ℝ E : ℝ) / 2 + (Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
  rw [hz, Real.rpow_zero]

/-- The explicit Gaussian density is the density of the same probability measure
used in the score and transport moment calculations. -/
theorem gaussianHeatMeasure_eq_withDensity (τ : ℝ≥0) (hτ : 0 < τ) (x : E) :
    gaussianHeatMeasure τ x = (volume : Measure E).withDensity
      (fun y => ENNReal.ofReal (gaussianHeatDensity τ x y)) := by
  let μ := (volume : Measure E).withDensity
    (fun y => ENNReal.ofReal (gaussianHeatDensity τ x y))
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal (gaussianHeatDensity_integrable τ hτ x).2
  apply Measure.ext_of_charFun
  ext w
  rw [gaussianHeatMeasure_charFun]
  have hd : (fun y => gaussianHeatDensity τ x y) = fun y =>
      (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(4 * (τ : ℝ))⁻¹ * ‖y - x‖ ^ 2) := by
    funext y
    unfold gaussianHeatDensity
    congr 2
    ring
  simp_rw [congrFun hd]
  rw [charFun_withDensity_exp_neg_mul_norm_sq _ (by positivity) _ (by positivity)]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [gaussian_normalization_complex (E := E) τ hτ, one_mul]
  congr 2
  have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast (NNReal.coe_pos.mpr hτ).ne'
  field_simp

end BorelMeasure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The geometric logarithmic weight and the Gaussian probability define the same measure. -/
theorem weightedVolume_gaussianLogWeight (τ : ℝ≥0) (hτ : 0 < τ) (x : E) :
    weightedVolume euclideanMetric (gaussianLogWeight τ x) = gaussianHeatMeasure τ x := by
  rw [weightedVolume, riemannianVolumeMeasure_euclideanMetric,
    gaussianHeatMeasure_eq_withDensity τ hτ]
  congr 1
  funext y
  rw [exp_neg_gaussianLogWeight τ hτ]

end RicciFlow.HeatTensors
