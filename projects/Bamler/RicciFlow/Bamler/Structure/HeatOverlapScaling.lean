/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialHeatOverlap

/-! # Scale normalization and a uniform positive initial overlap -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.PDE.RicciFlow.Entropy

namespace RicciFlow.Bamler.Structure

private theorem log_overlap (n : ℕ) {σ τ W C l N : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Real.log (selfsimilarHeatOverlapLower n σ τ W C l N) =
      Real.log (perelmanDensityPrefactor n σ) + (τ / σ) * W +
      (Real.log (perelmanDensityPrefactor n τ) - Real.log C) / l -
      Real.log (perelmanDensityPrefactor n τ) -
      (τ / σ + l⁻¹ - 1) * (N + (n : ℝ) / 2) := by
  have hpσ := prefactor_pos n hσ
  have hpτ := prefactor_pos n hτ
  unfold selfsimilarHeatOverlapLower
  rw [Real.log_mul (div_pos (mul_pos (mul_pos hpσ (Real.exp_pos _))
      (Real.exp_pos _)) hpτ).ne' (Real.exp_pos _).ne',
    Real.log_div (mul_pos (mul_pos hpσ (Real.exp_pos _)) (Real.exp_pos _)).ne' hpτ.ne',
    Real.log_mul (mul_pos hpσ (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hpσ.ne' (Real.exp_pos _).ne']
  simp only [Real.log_exp]
  ring

/-- The power-comparison normalization cancels the spatial scale exactly.
The remaining expression depends only on the ratio of the two time gaps. -/
theorem selfsimilarHeatOverlapLower_scaled_eq (n : ℕ) {σ τ W C l N : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hC : 0 < C) (hl : 0 < l) :
    let d := σ ^ ((n : ℝ) / 2)
    d * selfsimilarHeatOverlapLower n σ τ W (C * d ^ l / d) l N =
      Real.exp ((Real.log (perelmanDensityPrefactor n 1) - Real.log C) / l +
        ((n : ℝ) / 2) * (1 - l⁻¹) * Real.log (τ / σ) + (τ / σ) * W -
          (τ / σ + l⁻¹ - 1) * (N + (n : ℝ) / 2)) := by
  let d := σ ^ ((n : ℝ) / 2)
  have hd : 0 < d := Real.rpow_pos_of_pos hσ _
  have hdl : 0 < d ^ l := Real.rpow_pos_of_pos hd _
  have hp : 0 < (4 : ℝ) * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hleft : 0 < d * selfsimilarHeatOverlapLower n σ τ W (C * d ^ l / d) l N :=
    mul_pos hd (selfsimilarHeatOverlapLower_pos n hσ hτ)
  change d * selfsimilarHeatOverlapLower n σ τ W (C * d ^ l / d) l N = _
  rw [← Real.exp_log hleft]
  congr 1
  rw [Real.log_mul hd.ne' (selfsimilarHeatOverlapLower_pos n hσ hτ).ne',
    log_overlap n hσ hτ, Real.log_div (mul_pos hC hdl).ne' hd.ne',
    Real.log_mul hC.ne' hdl.ne', Real.log_rpow hd,
    log_prefactor n hσ, log_prefactor n hτ, log_prefactor n (by norm_num),
    Real.log_div hτ.ne' hσ.ne', Real.log_mul hp.ne' hσ.ne',
    Real.log_mul hp.ne' hτ.ne', mul_one]
  dsimp only [d]
  rw [Real.log_rpow hσ]
  field_simp
  ring

/-- A fixed positive overlap coefficient, selected before the flow and
radius. The scale ratio budget is `A` and the anchor lower bound is `-Y`. -/
def uniformHeatOverlapLower (n : ℕ) (Y A C l : ℝ) : ℝ :=
  Real.exp ((Real.log (perelmanDensityPrefactor n 1) - Real.log C) / l +
    ((n : ℝ) / 2) * (1 - l⁻¹) * Real.log A - A * |Y| -
      (A + l⁻¹ - 1) * ((n : ℝ) / 2))

theorem uniformHeatOverlapLower_pos (n : ℕ) (Y A C l : ℝ) :
    0 < uniformHeatOverlapLower n Y A C l := Real.exp_pos _

/-- For every allowed time ratio and anchor, normalized overlap has the
same positive lower bound. No compactness argument or flow data enter. -/
theorem uniformHeatOverlapLower_le_scaled (n : ℕ) {σ τ W C l Y A : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hC : 0 < C) (hl : 0 < l) (hl1 : l ≤ 1)
    (hA : τ / σ ≤ A) (hW : -Y ≤ W) :
    let d := σ ^ ((n : ℝ) / 2)
    uniformHeatOverlapLower n Y A C l ≤
      d * selfsimilarHeatOverlapLower n σ τ W (C * d ^ l / d) l 0 := by
  dsimp only
  rw [selfsimilarHeatOverlapLower_scaled_eq n hσ hτ hC hl]
  unfold uniformHeatOverlapLower
  apply Real.exp_le_exp.mpr
  have hα : 0 ≤ τ / σ := (div_pos hτ hσ).le
  have hinv : 1 ≤ l⁻¹ := (one_le_inv₀ hl).mpr hl1
  have hcoef : ((n : ℝ) / 2) * (1 - l⁻¹) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hinv)
  have hlog := mul_le_mul_of_nonpos_left (Real.log_le_log (div_pos hτ hσ) hA) hcoef
  have hWa : -|Y| ≤ W := (neg_le_neg (le_abs_self Y)).trans hW
  have hanchor := (mul_le_mul_of_nonneg_left hWa hα)
  have hY := mul_le_mul_of_nonneg_right hA (abs_nonneg Y)
  have hdim := mul_le_mul_of_nonneg_right hA (show 0 ≤ (n : ℝ) / 2 by positivity)
  linarith only [hlog, hanchor, hY, hdim]

end RicciFlow.Bamler.Structure
