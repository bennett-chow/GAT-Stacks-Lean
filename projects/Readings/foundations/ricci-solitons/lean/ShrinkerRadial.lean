/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary volume along minimizing geodesics on a gradient shrinker

The book obtains the scalar differential equation from the Jacobi fields
before the cut time. Here L is the logarithm of the density relative to
Euclidean polar volume and F is the potential along the geodesic.
-/

namespace RicciFlow.Geometry.ShrinkerRadial

open Set MeasureTheory
open scoped ENNReal

/-- The squared mismatch on the round cylinder for spherical speed b,
axial speed a and initial height z. -/
-- BEGIN READER cylinder_loss
theorem cylinder_loss (z a b t : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    1 + (z + a * t) ^ 2 / 4 - t * (a * (z + a * t) / 2) + t ^ 2 / 4 =
      1 + z ^ 2 / 4 + b ^ 2 * t ^ 2 / 4 := by
  linear_combination -t ^ 2 / 4 * h
-- END READER cylinder_loss

/-- The radial component and the squared perpendicular component of the gradient. -/
-- BEGIN READER radial_square
theorem radial_square {F v R W : ℝ} (t : ℝ) (h : F = R + v ^ 2 + W) :
    F - t * v + t ^ 2 / 4 = R + W + (v - t / 2) ^ 2 := by
  rw [h]
  ring
-- END READER radial_square

/-- Differentiate the expression for a fixed final radius r. The multiplied
trace equation involves no division at the center. -/
-- BEGIN READER endpoint_derivative
theorem endpoint_derivative {L U F V : ℝ → ℝ} {t l f q : ℝ} (r : ℝ)
    (hL : HasDerivAt L (U t) t) (hU : HasDerivAt U l t)
    (hF : HasDerivAt F (V t) t) (hV : HasDerivAt V f t)
    (heq : t * l + 2 * U t = t * (f - 1 / 2 - q)) :
    HasDerivAt (fun s => (s - r) * (L s + s * U s - s * V s + F s + s ^ 2 / 4) - s * L s)
      (F t - t * V t + t ^ 2 / 4 + t * (r - t) * q) t := by
  have i := hasDerivAt_id' t
  have b := (((hL.add (i.mul hU)).sub (i.mul hV)).add hF).add ((i.pow 2).div_const 4)
  apply (((i.sub_const r).mul b).sub (i.mul hL)).congr_deriv
  dsimp
  linear_combination (t - r) * heq
-- END READER endpoint_derivative

/-- Recover the exact loss of logarithmic density. The differential
equation is required only in the open interval. -/
-- BEGIN READER radial_identity
theorem radial_identity {r : ℝ} (hr : 0 < r) {L U F V Q : ℝ → ℝ}
    (h0 : L 0 = 0) (cL : ContinuousOn L (Icc 0 r)) (cU : ContinuousOn U (Icc 0 r))
    (cF : ContinuousOn F (Icc 0 r)) (cV : ContinuousOn V (Icc 0 r))
    (cQ : ContinuousOn Q (Icc 0 r))
    (h : ∀ t ∈ Ioo 0 r, ∃ l f : ℝ, HasDerivAt L (U t) t ∧ HasDerivAt U l t ∧
      HasDerivAt F (V t) t ∧ HasDerivAt V f t ∧ t * l + 2 * U t = t * (f - 1 / 2 - Q t)) :
    (∫ t in (0 : ℝ)..r, F t - t * V t + t ^ 2 / 4 + t * (r - t) * Q t) =
      r * (F 0 - L r) := by
  let G (s : ℝ) := (s - r) * (L s + s * U s - s * V s + F s + s ^ 2 / 4) - s * L s
  let D (s : ℝ) := F s - s * V s + s ^ 2 / 4 + s * (r - s) * Q s
  have cG : ContinuousOn G (Icc 0 r) := by unfold G; fun_prop
  have cD : ContinuousOn D (Icc 0 r) := by unfold D; fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt G (D t) t := by
    obtain ⟨l, f, hL, hU, hF, hV, he⟩ := h t ht
    exact endpoint_derivative r hL hU hF hV he
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le cG hd
    (cD.intervalIntegrable_of_Icc hr.le)).trans ?_
  simp only [G, h0]
  ring
-- END READER radial_identity

/-- A continuous nonnegative loss gives strict comparison when its
value at the center is positive. -/
-- BEGIN READER density_bound
theorem density_bound {r J c : ℝ} {D : ℝ → ℝ} (hr : 0 < r) (hJ : 0 < J)
    (hc : ContinuousOn D (Icc 0 r)) (hn : ∀ t ∈ Icc 0 r, 0 ≤ D t)
    (hi : (∫ t in (0 : ℝ)..r, D t) = r * (c - Real.log J)) :
    J ≤ Real.exp c ∧ (0 < D 0 → J < Real.exp c) := by
  constructor
  · have h := intervalIntegral.integral_nonneg (μ := volume) hr.le hn
    rw [hi] at h
    exact (Real.log_le_iff_le_exp hJ).mp (sub_nonneg.mp (nonneg_of_mul_nonneg_right h hr))
  · intro h0
    have h := intervalIntegral.integral_pos hr hc (fun t ht => hn t ⟨ht.1.le, ht.2⟩)
      ⟨0, ⟨le_rfl, hr.le⟩, h0⟩
    rw [hi] at h
    exact (Real.log_lt_iff_lt_exp hJ).mp (sub_pos.mp (pos_of_mul_pos_right h hr.le))
-- END READER density_bound

/-- The comparison on one minimizing ray, from the trace equation and
the velocity estimate. Here J is the density relative to Euclidean density. -/
-- BEGIN READER polar_bound
theorem polar_bound {r J : ℝ} (hr : 0 < r) (hJ : 0 < J) {L U F V Q : ℝ → ℝ}
    (h0 : L 0 = 0) (hlog : L r = Real.log J)
    (cL : ContinuousOn L (Icc 0 r)) (cU : ContinuousOn U (Icc 0 r))
    (cF : ContinuousOn F (Icc 0 r)) (cV : ContinuousOn V (Icc 0 r))
    (cQ : ContinuousOn Q (Icc 0 r)) (hq : ∀ t ∈ Icc 0 r, 0 ≤ Q t)
    (hv : ∀ t ∈ Icc 0 r, V t ^ 2 ≤ F t)
    (h : ∀ t ∈ Ioo 0 r, ∃ l f : ℝ, HasDerivAt L (U t) t ∧ HasDerivAt U l t ∧
      HasDerivAt F (V t) t ∧ HasDerivAt V f t ∧ t * l + 2 * U t = t * (f - 1 / 2 - Q t)) :
    J ≤ Real.exp (F 0) ∧ (0 < F 0 → J < Real.exp (F 0)) := by
  have hi := radial_identity hr h0 cL cU cF cV cQ h
  rw [hlog] at hi
  have hn (t : ℝ) (ht : t ∈ Icc 0 r) :
      0 ≤ F t - t * V t + t ^ 2 / 4 + t * (r - t) * Q t := by
    apply add_nonneg _ (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (hq t ht))
    nlinarith [hv t ht, sq_nonneg (V t - t / 2)]
  simpa using density_bound hr hJ (by fun_prop) hn hi
-- END READER polar_bound

/-- Integrate a bound for the exponential density on the part of a
tangent ball consisting of minimizing vectors. -/
-- BEGIN READER integrate_density
theorem integrate_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {U B : Set E} (h : U ⊆ B) {J : E → ℝ} {c : ℝ} (hJ : ∀ v ∈ U, J v ≤ Real.exp c) :
    (∫⁻ v in U, ENNReal.ofReal (J v) ∂μ) ≤ ENNReal.ofReal (Real.exp c) * μ B := by
  calc
    _ ≤ ∫⁻ _ in U, ENNReal.ofReal (Real.exp c) ∂μ :=
      setLIntegral_mono measurable_const fun v hv => ENNReal.ofReal_le_ofReal (hJ v hv)
    _ = ENNReal.ofReal (Real.exp c) * μ U := setLIntegral_const U _
    _ ≤ _ := mul_le_mul_right (measure_mono h) _
-- END READER integrate_density

end RicciFlow.Geometry.ShrinkerRadial
