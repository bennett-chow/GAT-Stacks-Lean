/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Rearrangement.DistributionRadius
import RicciFlow.Geometry.Comparison.Isoperimetry.Local
import Mathlib.Tactic.FieldSimp

/-! # Exact isoperimetric normalization of the actual distribution radius -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace RicciFlow.Analysis.Rearrangement
open RicciFlow.Geometry.Comparison.Isoperimetry

/-- The source Euclidean constant is finite, with its actual unit-ball volume. -/
theorem euclideanConstant_ne_top (n : ℕ) : euclideanConstant n ≠ ∞ := by
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
    measure_ball_lt_top.ne

/-- Real conversion of the same source constant, without changing normalization. -/
theorem euclideanConstant_toReal (n : ℕ) :
    (euclideanConstant n).toReal = (n : ℝ) ^ n *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simp only [euclideanConstant, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, measureReal_def]

/-- The relative isoperimetric factor with the exact prescribed Euclidean constant. -/
def isoperimetricFactor (n : ℕ) (I : ℝ) : ℝ :=
  (I / (euclideanConstant n).toReal) ^ (1 / (n : ℝ))

/-- Positive dimension and positive isoperimetric constant give a positive factor. -/
theorem isoperimetricFactor_pos {n : ℕ} (hn : 0 < n) {I : ℝ} (hI : 0 < I) :
    0 < isoperimetricFactor n I := by
  apply Real.rpow_pos_of_pos
  apply div_pos hI
  rw [euclideanConstant_toReal]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (real_unitBall_volume_pos n)

/-- The n-th power recovers the precise ratio of source and Euclidean constants. -/
theorem isoperimetricFactor_pow {n : ℕ} (hn : 0 < n) {I : ℝ} (hI : 0 ≤ I) :
    isoperimetricFactor n I ^ n = I / (euclideanConstant n).toReal := by
  have hd : 0 ≤ I / (euclideanConstant n).toReal := div_nonneg hI ENNReal.toReal_nonneg
  rw [isoperimetricFactor, ← Real.rpow_mul_natCast hd,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

/-- The Euclidean sphere factor of the actual distribution radius has exactly
the source volume power required in the isoperimetric inequality. -/
theorem distributionRadius_surfaceFactor_pow {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) (s : ℝ) :
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      distributionRadius n μ u s ^ (n - 1)) ^ n =
      (euclideanConstant n).toReal * μ.real {x | s < u x} ^ (n - 1) := by
  have hF : μ.real {x | s < u x} =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * distributionRadius n μ u s ^ n := by
    rw [distributionRadius_pow hn]
    exact (mul_div_cancel₀ _ (real_unitBall_volume_pos n).ne').symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hF ⊢
  rw [euclideanConstant_toReal, hF]
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm m (m + 1), pow_succ]
  ring

/-- A finite real area satisfying the original power inequality bounds the
exact Euclidean sphere factor by the relative isoperimetric factor. -/
theorem isoperimetricFactor_mul_surfaceFactor_le {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) (s : ℝ)
    {I A : ℝ} (hI : 0 < I) (hA : 0 ≤ A)
    (hiso : I * μ.real {x | s < u x} ^ (n - 1) ≤ A ^ n) :
    isoperimetricFactor n I * ((n : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ≤ A := by
  apply le_of_pow_le_pow_left₀ hn.ne' hA
  rw [mul_pow, isoperimetricFactor_pow hn hI.le, distributionRadius_surfaceFactor_pow hn]
  have hc : (euclideanConstant n).toReal ≠ 0 := by
    rw [euclideanConstant_toReal]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))
      (real_unitBall_volume_pos n).ne'
  rwa [← mul_assoc, div_mul_cancel₀ _ hc]

/-- For the endpoint defect convention, the relative factor is exactly the
n-th root of one minus the defect. -/
theorem isoperimetricFactor_source {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    isoperimetricFactor n ((1 - δ) * (euclideanConstant n).toReal) =
      (1 - δ) ^ (1 / (n : ℝ)) := by
  have hc : (euclideanConstant n).toReal ≠ 0 := by
    rw [euclideanConstant_toReal]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))
      (real_unitBall_volume_pos n).ne'
  rw [isoperimetricFactor, mul_div_cancel_right₀ _ hc]

/-- The extended-nonnegative source inequality yields the sharp real sphere
bound once the actual source volume and boundary area are finite. Infinity is
never silently converted to zero. -/
theorem surfaceFactor_le_of_ennreal_isoperimetry {X : Type*} [MeasurableSpace X]
    {n : ℕ} (hn : 0 < n) (μ : Measure X) (u : X → ℝ) (s : ℝ)
    {δ : ℝ} (hδ : δ < 1) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hvol : μ {x | s < u x} ≠ ∞)
    (hiso : ENNReal.ofReal (1 - δ) * euclideanConstant n *
      μ {x | s < u x} ^ (n - 1) ≤ A ^ n) :
    (1 - δ) ^ (1 / (n : ℝ)) * ((n : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        distributionRadius n μ u s ^ (n - 1)) ≤ A.toReal := by
  have hm : μ {x | s < u x} = ENNReal.ofReal (μ.real {x | s < u x}) :=
    (ENNReal.ofReal_toReal hvol).symm
  rw [hm] at hiso
  have hi := ENNReal.toReal_mono (ENNReal.pow_ne_top hA) hiso
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hδ.le),
    ENNReal.toReal_ofReal measureReal_nonneg] at hi
  have hc : 0 < (euclideanConstant n).toReal := by
    rw [euclideanConstant_toReal]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hn) _) (real_unitBall_volume_pos n)
  have he := isoperimetricFactor_mul_surfaceFactor_le hn μ u s
    (mul_pos (sub_pos.mpr hδ) hc) ENNReal.toReal_nonneg hi
  rwa [isoperimetricFactor_source hn δ] at he

end RicciFlow.Analysis.Rearrangement
