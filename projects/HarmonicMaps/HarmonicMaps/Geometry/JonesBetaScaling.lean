/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBeta
import HarmonicMaps.MeasureTheory.Affine
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Geometric invariance of Jones beta numbers

The squared Jones number is homogeneous in the measure, invariant under
translation, and transforms with weight `|c|⁻ᵏ` under the pushforward by scalar
multiplication. Consequently, translating a ball to the origin, dilating its
radius to one, and multiplying the pushed-forward measure by `r⁻ᵏ` preserves
its Jones number.

These statements hold for arbitrary Borel measures on real normed spaces;
finite-dimensionality of each competing plane is part of `jonesBetaSq` itself.
Open-ball preimages are used exactly, without discarding boundary mass.

Source convention: Chow--Jiang--Naber, `Chapter2.tex`, `d:jones_beta`,
`received-2026-10-23`; normalized second-moment consumer in `Chapter7.tex`,
`p:beta_second_moment`.
-/

open Metric
open scoped ENNReal Pointwise
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Multiplying a measure by a positive finite constant multiplies its squared
Jones number by the same constant. -/
theorem Measure.jonesBetaSq_smul (μ : Measure E) (c : ℝ≥0∞) (hc₀ : c ≠ 0) (hctop : c ≠ ∞)
    (k : ℕ) (x : E) (r : ℝ) :
    (c • μ).jonesBetaSq k x r = c * μ.jonesBetaSq k x r := by
  simp only [Measure.jonesBetaSq, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  rw [mul_left_comm c ((ENNReal.ofReal r)⁻¹ ^ (k + 2))]
  congr 1
  simp_rw [ENNReal.mul_iInf_of_ne hc₀ hctop]

variable [BorelSpace E]

/-- Simultaneously translating a measure and the ball center preserves Jones beta. -/
theorem Measure.jonesBetaSq_map_add_left (μ : Measure E) (a : E)
    (k : ℕ) (x : E) (r : ℝ) :
    (μ.map (fun y ↦ a + y)).jonesBetaSq k (a + x) r = μ.jonesBetaSq k x r := by
  classical
  simp only [Measure.jonesBetaSq]
  congr 1
  have hsurj : Function.Surjective (fun s : AffineSubspace ℝ E ↦ a +ᵥ s) := by
    intro s
    exact ⟨(-a) +ᵥ s, by simp⟩
  refine (hsurj.iInf_congr _ ?_).symm
  intro s
  simp only [AffineSubspace.coe_pointwise_vadd, Set.vadd_set_nonempty]
  rw [AffineSubspace.pointwise_vadd_direction]
  refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ ?_
  rw [setLIntegral_map measurableSet_ball (by fun_prop) (by fun_prop)]
  have hball : (fun y ↦ a + y) ⁻¹' Metric.ball (a + x) r = Metric.ball x r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_add_left]
  rw [hball]
  apply lintegral_congr
  intro y
  congr 2
  exact Metric.infDist_image (IsometryEquiv.addLeft a).isometry

/-- Pushing a measure forward by multiplication by `c ≠ 0` changes squared Jones
beta by `|c|⁻ᵏ` when the center and radius are scaled as well. -/
theorem Measure.jonesBetaSq_map_smul (μ : Measure E) (c : ℝ) (hc : c ≠ 0)
    (k : ℕ) (x : E) (r : ℝ) :
    (μ.map (fun y ↦ c • y)).jonesBetaSq k (c • x) (‖c‖ * r) =
      (ENNReal.ofReal ‖c‖)⁻¹ ^ k * μ.jonesBetaSq k x r := by
  classical
  have hC₀ : ENNReal.ofReal ‖c‖ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (norm_pos_iff.mpr hc)
  have hCtop : ENNReal.ofReal ‖c‖ ≠ ∞ := ENNReal.ofReal_ne_top
  have hsurj : Function.Surjective (fun s : AffineSubspace ℝ E ↦ c • s) := by
    intro s
    refine ⟨c⁻¹ • s, ?_⟩
    change c • (c⁻¹ • s) = s
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hball : (fun y : E ↦ c • y) ⁻¹' Metric.ball (c • x) (‖c‖ * r) =
      Metric.ball x r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_smul₀,
      mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hc)]
  have herr :
      (⨅ (s : AffineSubspace ℝ E) (_ : (s : Set E).Nonempty)
        (_ : FiniteDimensional ℝ s.direction) (_ : Module.finrank ℝ s.direction = k),
          ∫⁻ y in Metric.ball (c • x) (‖c‖ * r),
            ENNReal.ofReal (Metric.infDist y (s : Set E) ^ 2) ∂μ.map (fun y ↦ c • y)) =
      ENNReal.ofReal ‖c‖ ^ 2 *
      (⨅ (s : AffineSubspace ℝ E) (_ : (s : Set E).Nonempty)
        (_ : FiniteDimensional ℝ s.direction) (_ : Module.finrank ℝ s.direction = k),
          ∫⁻ y in Metric.ball x r, ENNReal.ofReal (Metric.infDist y (s : Set E) ^ 2) ∂μ) := by
    simp_rw [ENNReal.mul_iInf_of_ne (pow_ne_zero 2 hC₀) (ENNReal.pow_ne_top hCtop)]
    refine (hsurj.iInf_congr _ ?_).symm
    intro s
    simp only [AffineSubspace.coe_smul, Set.smul_set_nonempty]
    rw [AffineSubspace.direction_smul hc]
    refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ iInf_congr fun _ ↦ ?_
    rw [setLIntegral_map measurableSet_ball (by fun_prop) (by fun_prop), hball]
    simp_rw [infDist_smul₀ hc, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2]
    exact lintegral_const_mul _ (by fun_prop)
  have hcoeff : ((ENNReal.ofReal ‖c‖ * ENNReal.ofReal r)⁻¹) ^ (k + 2) *
      ENNReal.ofReal ‖c‖ ^ 2 =
      (ENNReal.ofReal ‖c‖)⁻¹ ^ k * (ENNReal.ofReal r)⁻¹ ^ (k + 2) := by
    rw [ENNReal.mul_inv (Or.inl hC₀) (Or.inl hCtop), mul_pow,
      pow_add (ENNReal.ofReal ‖c‖)⁻¹ k 2]
    calc
      _ = (ENNReal.ofReal ‖c‖)⁻¹ ^ k * (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
          ((ENNReal.ofReal ‖c‖)⁻¹ ^ 2 * ENNReal.ofReal ‖c‖ ^ 2) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by
        rw [← mul_pow, ENNReal.inv_mul_cancel hC₀ hCtop, one_pow, mul_one]
  simp only [Measure.jonesBetaSq]
  rw [herr, ENNReal.ofReal_mul (norm_nonneg _), ← mul_assoc, hcoeff, mul_assoc]

/-- Dimensional rescaling preserves every radius, not only the unit query. -/
theorem Measure.jonesBetaSq_rescale_radius (μ : Measure E) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ((ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun y => t⁻¹ • y)).jonesBetaSq k 0 s =
      μ.jonesBetaSq k 0 (t * s) := by
  have hscaled := μ.jonesBetaSq_map_smul t⁻¹ (inv_ne_zero ht.ne') k (0 : E) (t * s)
  have hnorm : ‖t⁻¹‖ = t⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr ht.le)
  simp only [smul_zero, hnorm, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul,
    ENNReal.ofReal_inv_of_pos ht, inv_inv] at hscaled
  have hT : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  rw [Measure.jonesBetaSq_smul _ _
    (pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hT)), hscaled,
    ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hT ENNReal.ofReal_ne_top,
    one_pow, one_mul]

/-- Normalized squared fitting error of the same affine plane is unchanged
under simultaneous dimensional rescaling of the measure, radius and plane. -/
theorem Measure.normalized_affine_fit_rescale (μ : Measure E) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (s : ℝ) (L : AffineSubspace ℝ E) :
    (ENNReal.ofReal s)⁻¹ ^ (k + 2) *
        (∫⁻ y in ball (0 : E) s,
          ENNReal.ofReal (infDist y ((t⁻¹ • L : AffineSubspace ℝ E) : Set E) ^ 2)
            ∂((ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun y => t⁻¹ • y))) =
      (ENNReal.ofReal (t * s))⁻¹ ^ (k + 2) *
        ∫⁻ y in ball (0 : E) (t * s), ENNReal.ofReal (infDist y (L : Set E) ^ 2) ∂μ := by
  rw [Measure.setLIntegral_rescale_ball μ k ht s]
  simp_rw [AffineSubspace.coe_smul, infDist_smul₀ (inv_ne_zero ht.ne'),
    mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _) 2,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht]
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.ofReal_mul ht.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr ht))
      (Or.inl ENNReal.ofReal_ne_top), mul_pow]
  simp only [pow_add]
  ac_rfl

/-- The dimensionally rescaled measure on the unit ball has the original Jones
number. Mass normalization by the mass of the ball is a separate operation. -/
theorem Measure.jonesBetaSq_rescale (μ : Measure E) (k : ℕ) (x : E) (r : ℝ) (hr : 0 < r) :
    ((ENNReal.ofReal r)⁻¹ ^ k •
      μ.map (fun y ↦ r⁻¹ • (y - x))).jonesBetaSq k 0 1 = μ.jonesBetaSq k x r := by
  have hmap : μ.map (fun y ↦ r⁻¹ • (y - x)) =
      (μ.map (fun y ↦ -x + y)).map (fun y ↦ r⁻¹ • y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext y
    simp only [Function.comp_apply, sub_eq_add_neg, add_comm]
  have htrans : (μ.map (fun y ↦ -x + y)).jonesBetaSq k 0 r = μ.jonesBetaSq k x r := by
    simpa only [neg_add_cancel] using μ.jonesBetaSq_map_add_left (-x) k x r
  rw [hmap, Measure.jonesBetaSq_rescale_radius _ k hr 1, mul_one, htrans]

end MeasureTheory
