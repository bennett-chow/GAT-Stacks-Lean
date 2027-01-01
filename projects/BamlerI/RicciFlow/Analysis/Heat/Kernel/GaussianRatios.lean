/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanEquation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Translated Gaussian ratios and strict-interior decay

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open Filter Real InnerProductSpace
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exact ratio of a shifted Gaussian to its terminal value at a unit - direction point. -/
theorem shiftedGaussian_ratio {e : V} (he : ‖e‖ = 1) (a L : ℝ)
    {t : ℝ} (ht : -1 < t) (x : V) :
    shiftedGaussian (L • e) t x / shiftedGaussian (L • e) 1 (a • e) =
      ((Real.sqrt 2) ^ Module.finrank ℝ V / (Real.sqrt (1 + t)) ^ Module.finrank ℝ V) *
        Real.exp ((a - L) ^ 2 / 8 - ‖x - L • e‖^2 / (4 * (1 + t))) := by
  have hn : ‖a • e - L • e‖^2 = (a - L) ^ 2 := by
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [shiftedGaussian_formula _ ht, shiftedGaussian_formula _ (by norm_num)]
  rw [hn]
  norm_num only [show (1:ℝ) + 1=2 from by norm_num, show (4:ℝ) * 2=8 from by norm_num]
  rw [Real.exp_sub]
  have hs : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hs, Real.exp_ne_zero]
  simp only [← Real.exp_add, neg_add_cancel]

/-- Exact terminal ratio at the origin and the prescribed displaced point. -/
theorem shiftedGaussian_ratio_origin {e : V} (he : ‖e‖ = 1) (a L : ℝ) :
    shiftedGaussian (L • e) 1 0 / shiftedGaussian (L • e) 1 (a • e) =
      Real.exp ((a ^ 2 - 2 * a * L) / 8) := by
  rw [shiftedGaussian_ratio he a L (by norm_num)]
  have hn : ‖(0:V) - L • e‖^2 = L ^ 2 := by
    simp only [zero_sub, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hn]
  norm_num
  ring

/-- A uniform quadratic - exponential majorant on every bounded strict - interior cylinder. -/
theorem shiftedGaussian_ratio_bound {e : V} (he : ‖e‖ = 1) (a : ℝ)
    {R T L t : ℝ} (hR : 0 ≤ R)
    (hL : R ≤ L) (ht : t ∈ Set.Icc 0 T) {x : V} (hx : ‖x‖ ≤ R) :
    shiftedGaussian (L • e) t x / shiftedGaussian (L • e) 1 (a • e) ≤
      (Real.sqrt 2) ^ Module.finrank ℝ V *
        Real.exp ((a - L) ^ 2 / 8 - (L - R) ^ 2 / (4 * (1 + T))) := by
  rw [shiftedGaussian_ratio he a L (by linarith [ht.1])]
  have hs : 1 ≤ Real.sqrt (1 + t) :=
    (Real.le_sqrt (by norm_num) (by linarith [ht.1])).mpr (by nlinarith [ht.1])
  have hp := one_le_pow₀ (n := Module.finrank ℝ V) hs
  have hcoeff : (Real.sqrt 2) ^ Module.finrank ℝ V / (Real.sqrt (1 + t)) ^ Module.finrank ℝ V ≤
      (Real.sqrt 2) ^ Module.finrank ℝ V := div_le_self (by positivity) hp
  have hnorm : L - R ≤ ‖x - L • e‖ := by
    have h := norm_sub_norm_le (L • e) x
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (hR.trans hL), norm_sub_rev] at h
    linarith
  have hsq : (L - R) ^ 2 ≤ ‖x - L • e‖^2 := sq_le_sq₀ (sub_nonneg.mpr hL) (norm_nonneg _)
    |>.mpr hnorm
  have hdiv : (L - R) ^ 2 / (4 * (1 + T)) ≤ ‖x - L • e‖^2 / (4 * (1 + t)) := by
    apply div_le_div₀ (by positivity) hsq (by linarith [ht.1])
    linarith [ht.2]
  exact mul_le_mul hcoeff (Real.exp_le_exp.mpr (sub_le_sub_left hdiv _))
    (Real.exp_pos _).le (by positivity)

/-- The strict - interior Gaussian majorant tends to zero as the center escapes. -/
theorem gaussian_ratio_bound_tendsto (a R : ℝ) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1) :
    Tendsto (fun L : ℝ => (Real.sqrt 2) ^ Module.finrank ℝ V *
      Real.exp ((a - L) ^ 2 / 8 - (L - R) ^ 2 / (4 * (1 + T)))) atTop (𝓝 0) := by
  let A : ℝ := 1 / 8 - 1 / (4 * (1 + T))
  let B : ℝ := -a / 4 + R / (2 * (1 + T))
  let C : ℝ := a ^ 2 / 8 - R ^ 2 / (4 * (1 + T))
  have hA : A < 0 := by
    dsimp [A]
    have ht : 0 < 1 + T := by linarith
    field_simp
    nlinarith
  have hlim : Tendsto (fun L : ℝ => Real.exp (A * L ^ 2 + B * L)) atTop (𝓝 0) :=
    (rexp_neg_quadratic_isLittleO_rpow_atTop hA B 0).tendsto_zero_of_tendsto (y := (1 : ℝ))
      (by simpa only [Real.rpow_zero] using tendsto_const_nhds (x := (1 : ℝ)))
  have heq : (fun L : ℝ => (Real.sqrt 2) ^ Module.finrank ℝ V *
      Real.exp ((a - L) ^ 2 / 8 - (L - R) ^ 2 / (4 * (1 + T)))) =
      fun L => ((Real.sqrt 2) ^ Module.finrank ℝ V * Real.exp C) * Real.exp (A * L ^ 2 + B *
        L) := by
    funext L
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp [A,B,C]
    field_simp
    ring
  rw [heq]
  simpa using hlim.const_mul ((Real.sqrt 2) ^ Module.finrank ℝ V * Real.exp C)

end DifferentialGeometry.Analysis.Parabolic.Euclidean

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
open Filter Real
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The terminal Gaussian value at the fixed displaced point tends to zero. -/
theorem shiftedGaussian_target_tendsto {e : V} (he : ‖e‖ = 1) (a : ℝ) :
    Tendsto (fun L : ℝ => shiftedGaussian (L • e) 1 (a • e)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℝ => Real.exp ((-1 / 8) * L ^ 2 + (a / 4) * L)) atTop (𝓝 0) :=
    (rexp_neg_quadratic_isLittleO_rpow_atTop (by norm_num : (-1 / 8:ℝ)<0) (a / 4)
      0).tendsto_zero_of_tendsto (y := (1 : ℝ))
      (by simpa only [Real.rpow_zero] using tendsto_const_nhds (x := (1 : ℝ)))
  have heq : (fun L : ℝ => shiftedGaussian (L • e) 1 (a • e)) =
      fun L => ((Real.sqrt 2) ^ Module.finrank ℝ V)⁻¹ * Real.exp (-a ^ 2 / 8) *
        Real.exp ((-1 / 8) * L ^ 2 + (a / 4) * L) := by
    funext L
    rw [shiftedGaussian_formula _ (by norm_num), ← sub_smul, norm_smul,
      he, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num only [show (1:ℝ) + 1=2 from by norm_num, show (4:ℝ) * 2=8 from by norm_num]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  simpa using hlim.const_mul (((Real.sqrt 2) ^ Module.finrank ℝ V)⁻¹ * Real.exp (-a ^ 2 / 8))

/-- The origin - to - displaced - point terminal Gaussian ratio tends to zero. -/
theorem shiftedGaussian_origin_ratio_tendsto {e : V} (he : ‖e‖ = 1) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => shiftedGaussian (L • e) 1 0 /
      shiftedGaussian (L • e) 1 (a • e)) atTop (𝓝 0) := by
  simp_rw [shiftedGaussian_ratio_origin he]
  have hlin : Tendsto (fun L : ℝ => -(a / 4) * L) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hsum : Tendsto (fun L : ℝ => a ^ 2 / 8 + -(a / 4) * L) atTop atBot :=
    tendsto_const_nhds.add_atBot hlin
  apply Real.tendsto_exp_atBot.comp
  convert hsum using 1
  funext L
  ring

end DifferentialGeometry.Analysis.Parabolic.Euclidean
