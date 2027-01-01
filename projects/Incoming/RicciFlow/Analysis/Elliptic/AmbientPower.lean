/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Changing the smooth reference volume to a vanishing volume

Write f and J for the adapted and ambient densities in the same
resolution volume. The density to estimate is f / J in the measure
with weight J. Fix one inverse moment of J. A weighted arithmetic
mean gives an explicit exponent with no limiting Hölder argument.
-/

open Filter

namespace Real

/-- An explicit choice of positive exponent gain and mixing weight. -/
theorem exists_ambient_weights {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    ∃ t ε : ℝ, 0 < t ∧ t < 1 ∧ 0 < ε ∧ p * (1 - t) = 1 + ε ∧ b * t = ε := by
  have pos : 0 < p + b := by linarith
  let t := (p - 1) / (p + b)
  have ht : 0 < t := div_pos (by linarith) pos
  refine ⟨t, b * t, ht, (div_lt_one pos).mpr (by linarith), mul_pos hb ht, ?_, rfl⟩
  have eq : t * (p + b) = p - 1 := div_mul_cancel₀ _ pos.ne'
  linarith

/-- The extra power costs exactly the inverse Jacobian at exponent
epsilon. The two moments on the right are with respect to the same
reference measure. -/
theorem ambient_power_le {f J p b t ε : ℝ} (hf : 0 < f) (hj : 0 < J)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p * (1 - t) = 1 + ε) (hb : b * t = ε) :
    J * (f / J) ^ (1 + ε) ≤ (1 - t) * f ^ p + t * J ^ (-b) := by
  have am := geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht') ht
    (rpow_nonneg hf.le p) (rpow_nonneg hj.le (-b)) (by ring)
  rw [← rpow_mul hf.le, ← rpow_mul hj.le, hp, neg_mul, hb] at am
  have cancel : J * (J ^ (1 + ε))⁻¹ = J ^ (-ε) := by
    rw [← rpow_neg hj.le]
    calc
      _ = J ^ (1 : ℝ) * J ^ (-(1 + ε)) := by rw [rpow_one]
      _ = J ^ (-ε) := by rw [← rpow_add hj]; ring_nf
  rw [div_rpow hf.le hj.le, div_eq_mul_inv, mul_left_comm, cancel]
  exact am

end Real

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Higher integrability of the ratio in the actual ambient measure.
The two input moments and almost everywhere positivity are essential
data. The existence of a holomorphic minor is a geometric question. -/
theorem integrable_ambient_ratio {f J : X → ℝ} {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    (mf : Measurable f) (mj : Measurable J)
    (hf : ∀ᵐ x ∂μ, 0 < f x) (hj : ∀ᵐ x ∂μ, 0 < J x)
    (af : Integrable (fun x => f x ^ p) μ) (aj : Integrable (fun x => J x ^ (-b)) μ) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun x => (f x / J x) ^ (1 + ε))
      (μ.withDensity (fun x => ENNReal.ofReal (J x))) := by
  obtain ⟨t, ε, ht, ht', he, eq, eq'⟩ := Real.exists_ambient_weights hp hb
  refine ⟨ε, he, ?_⟩
  rw [integrable_withDensity_iff_integrable_smul' mj.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine ((af.const_mul (1 - t)).add (aj.const_mul t)).mono' ?_ ?_
  · exact (mj.ennreal_ofReal.ennreal_toReal.mul ((mf.div mj).pow_const _)).aestronglyMeasurable
  filter_upwards [hf, hj] with x hx hy
  rw [smul_eq_mul, ENNReal.toReal_ofReal hy.le, Real.norm_of_nonneg
    (mul_nonneg hy.le (Real.rpow_nonneg (div_pos hx hy).le _))]
  exact Real.ambient_power_le hx hy ht.le ht'.le eq eq'

end MeasureTheory
