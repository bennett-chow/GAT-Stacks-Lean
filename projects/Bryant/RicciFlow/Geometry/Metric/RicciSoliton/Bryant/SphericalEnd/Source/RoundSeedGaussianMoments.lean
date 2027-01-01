/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NativeRoundGaussian

/-! # The two exponential moments distinguish the axial center of a round Gaussian -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal
namespace BryantBlueprint

/-- Native round shrinker probability translated along the axial line. -/
def roundShiftedLaw (t m : ℝ) : Measure RoundCylinder :=
  let area := (volume : Measure (Euc 4)).toSphere
  ((area univ)⁻¹ • area).prod (gaussianReal m (Real.toNNReal (-2 * t)))

@[simp] theorem roundShiftedLaw_zero (t : ℝ) : roundShiftedLaw t 0 = cylinderConjugate t := rfl

/-- The physical variance convention gives the exponent km−tk². The constant
addition in the test permits direct use of an exponential heat wave. -/
theorem lintegral_exp_roundShiftedLaw {t : ℝ} (ht : t < 0) (m k B : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (k * x.2 + B)) ∂roundShiftedLaw t m =
      ENNReal.ofReal (Real.exp (k * m - t * k ^ 2 + B)) := by
  let A := (volume : Measure (Euc 4)).toSphere
  let η := (A univ)⁻¹ • A
  let : NeZero A := ⟨Measure.toSphere_ne_zero _⟩
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure ((A univ)⁻¹ • A))
  let v := Real.toNNReal (-2 * t)
  let μ := gaussianReal m v
  change ∫⁻ x, ENNReal.ofReal (Real.exp (k * x.2 + B)) ∂η.prod μ = _
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, measure_univ, mul_one]
  have hme : Integrable (fun z => Real.exp (k * z)) μ := integrable_exp_mul_gaussianReal k
  have hraw := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := v)) k
  change ∫ z, Real.exp (k * z) ∂μ = Real.exp _ at hraw
  have he (z : ℝ) : Real.exp (k * z + B) = Real.exp (k * z) * Real.exp B := Real.exp_add _ _
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal (hme.mul_const _) (Eventually.of_forall
    fun z => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), integral_mul_const, hraw,
    ← Real.exp_add]
  congr 2
  change m * k + (Real.toNNReal (-2 * t) : ℝ) * k ^ 2 / 2 + B = _
  rw [Real.coe_toNNReal _ (by linarith)]
  ring

end BryantBlueprint
