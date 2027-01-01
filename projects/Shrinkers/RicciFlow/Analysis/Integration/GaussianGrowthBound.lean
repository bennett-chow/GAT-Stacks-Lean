/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Estimates.GaussianTail
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Uniform Gaussian mass from polynomial-exponential ball growth -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration

/-- A finite numerical majorant depending only on the dimension, ball-growth
constants, Gaussian parameter and upper spatial scale. -/
def gaussianGrowthBound (n : ℕ) (C D c S : ℝ) : ℝ :=
  C * Real.exp ((n : ℝ) + D * S) *
    ∑' k : ℕ, Real.exp (-c⁻¹ * (k : ℝ) ^ 2 + ((n : ℝ) + D * S) * k)

private theorem growth_shell_bound (n k : ℕ) {C D c s S : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S) :
    (s ^ n)⁻¹ * Real.exp (-((k : ℝ) * s) ^ 2 / (c * s ^ 2)) *
        (C * (((k : ℝ) + 1) * s) ^ n * Real.exp (D * (((k : ℝ) + 1) * s))) ≤
      C * Real.exp ((n : ℝ) + D * S) *
        Real.exp (-c⁻¹ * (k : ℝ) ^ 2 + ((n : ℝ) + D * S) * k) := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp : ((k : ℝ) + 1) ^ n ≤ Real.exp ((n : ℝ) * ((k : ℝ) + 1)) := by
    have hb : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) + 1) := by
      linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) hb n
    simpa only [← Real.exp_nat_mul] using h
  have ht : D * (((k : ℝ) + 1) * s) ≤ D * (((k : ℝ) + 1) * S) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsS (by positivity)) hD
  have heq : -((k : ℝ) * s) ^ 2 / (c * s ^ 2) = -c⁻¹ * (k : ℝ) ^ 2 := by
    field_simp
  have halg : (s ^ n)⁻¹ * Real.exp (-((k : ℝ) * s) ^ 2 / (c * s ^ 2)) *
        (C * (((k : ℝ) + 1) * s) ^ n * Real.exp (D * (((k : ℝ) + 1) * s))) =
      C * (((k : ℝ) + 1) ^ n * Real.exp (D * (((k : ℝ) + 1) * s))) *
        Real.exp (-c⁻¹ * (k : ℝ) ^ 2) := by
    rw [heq, mul_pow]
    field_simp
  rw [halg]
  calc
    _ ≤ C * (Real.exp ((n : ℝ) * ((k : ℝ) + 1)) *
        Real.exp (D * (((k : ℝ) + 1) * S))) * Real.exp (-c⁻¹ * (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul hp (Real.exp_le_exp.mpr ht)
          (Real.exp_pos _).le (Real.exp_pos _).le) hC) (Real.exp_pos _).le
    _ = _ := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def scaledAnnulus {X : Type*} [PseudoMetricSpace X]
    (p : X) (s : ℝ) (k : ℕ) : Set X :=
  {x | (k : ℝ) * s ≤ dist p x ∧ dist p x < ((k : ℝ) + 1) * s}

private theorem scaledAnnulus_cover {X : Type*} [PseudoMetricSpace X]
    (p : X) {s : ℝ} (hs : 0 < s) : (univ : Set X) ⊆ ⋃ k, scaledAnnulus p s k := by
  intro x _
  let k := ⌊dist p x / s⌋₊
  refine mem_iUnion.mpr ⟨k, ?_⟩
  constructor
  · exact (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg dist_nonneg hs.le))
  · exact (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (dist p x / s))

/-- A common small-radius ball-growth bound gives a common mass bound for the
actual normalized Gaussian at every positive scale below the stated upper scale. -/
theorem lintegral_scaled_gaussian_le_of_ball_growth
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (n : ℕ) {C D c s S : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    ∫⁻ x, ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ ≤
      ENNReal.ofReal (gaussianGrowthBound n C D c S) := by
  have hterm (k : ℕ) :
      ∫⁻ x in scaledAnnulus p s k,
        ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ ≤
      ENNReal.ofReal (C * Real.exp ((n : ℝ) + D * S) *
        Real.exp (-c⁻¹ * (k : ℝ) ^ 2 + ((n : ℝ) + D * S) * k)) := by
    let w : ℝ := (s ^ n)⁻¹ * Real.exp (-((k : ℝ) * s) ^ 2 / (c * s ^ 2))
    have hw : 0 ≤ w := by dsimp [w]; positivity
    have hpoint : ∀ x ∈ scaledAnnulus p s k,
        ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ≤
          ENNReal.ofReal w := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact neg_le_neg ((sq_le_sq₀ (by positivity) dist_nonneg).mpr hx.1)
    have hsub : scaledAnnulus p s k ⊆ Metric.ball p (((k : ℝ) + 1) * s) := by
      intro x hx
      simpa only [Metric.mem_ball, dist_comm] using hx.2
    calc
      _ ≤ ∫⁻ _x in scaledAnnulus p s k, ENNReal.ofReal w ∂μ :=
        setLIntegral_mono measurable_const hpoint
      _ = ENNReal.ofReal w * μ (scaledAnnulus p s k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal w * μ (Metric.ball p (((k : ℝ) + 1) * s)) :=
        mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal w * ENNReal.ofReal
          (C * (((k : ℝ) + 1) * s) ^ n * Real.exp (D * (((k : ℝ) + 1) * s))) :=
        mul_le_mul_right (hball _ (by positivity)) _
      _ = ENNReal.ofReal (w *
          (C * (((k : ℝ) + 1) * s) ^ n * Real.exp (D * (((k : ℝ) + 1) * s)))) :=
        (ENNReal.ofReal_mul hw).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (growth_shell_bound n k hC hD hc hs hsS)
  have hsum := DifferentialGeometry.Analysis.summable_exp_neg_mul_sq_add_mul
    c⁻¹ ((n : ℝ) + D * S) (inv_pos.mpr hc)
  calc
    _ = ∫⁻ x in (univ : Set X),
        ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ := by
      rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in ⋃ k, scaledAnnulus p s k,
        ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ :=
      lintegral_mono_set (scaledAnnulus_cover p hs)
    _ ≤ ∑' k, ∫⁻ x in scaledAnnulus p s k,
        ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * Real.exp ((n : ℝ) + D * S) *
        Real.exp (-c⁻¹ * (k : ℝ) ^ 2 + ((n : ℝ) + D * S) * k)) :=
      ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (hsum.mul_left (C * Real.exp ((n : ℝ) + D * S))), tsum_mul_left]
      rfl

end RicciFlow.Analysis.Integration
