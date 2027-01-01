/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialFullDimensionParameters

/-! # A uniform threshold for the literal section 14 good-time error

The numerical choices precede all flows, kernels, poles and coordinates.
They combine the actual full-dimensional radial threshold with the explicit
Hessian/Gram/potential-defect bound in `StrongSplittingGoodTime`.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- A dimension/entropy/accuracy threshold for the actual good-time construction. -/
def entropyRigidityGoodTimeThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  let σ := min (1 / 2) (min (ε / 4) (ε / (8 * ((n : ℝ) + 1))) ^ 2)
  min (1 / 8) (min (σ / (2 * ((n : ℝ) + 1)))
    (min (ε / (72 * ((n : ℝ) + 1) ^ 2)) (almostRadialFullDimensionThreshold n Y σ)))

/-- The common threshold is positive and makes the full explicit good-time
error at most epsilon, for every nonnegative delta below it and every dimension. -/
theorem entropyRigidityGoodTimeThreshold_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let σ := min (1 / 2) (min (ε / 4) (ε / (8 * ((n : ℝ) + 1))) ^ 2)
    0 < entropyRigidityGoodTimeThreshold n Y ε ∧ σ ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ entropyRigidityGoodTimeThreshold n Y ε →
        δ ≤ 1 / 8 ∧ δ ≤ almostRadialFullDimensionThreshold n Y σ ∧
          Real.sqrt 2 * (n : ℝ) * Real.sqrt (2 * (n : ℝ) * δ + σ) +
            18 * (n : ℝ) ^ 2 * δ + (2 * (n : ℝ) * δ + σ) / 4 ≤ ε := by
  let m : ℝ := (n : ℝ) + 1
  let c := min (ε / 4) (ε / (8 * m))
  let σ := min (1 / 2) (c ^ 2)
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : 0 < c := lt_min (by positivity) (by dsimp [m]; positivity)
  have hσ : 0 < σ := lt_min (by norm_num) (sq_pos_of_pos hc)
  have hσhalf : σ ≤ 1 / 2 := min_le_left _ _
  have hσsq : σ ≤ c ^ 2 := min_le_right _ _
  have hroot : Real.sqrt σ ≤ ε / (8 * m) :=
    (Real.sqrt_le_sqrt hσsq).trans (by rw [Real.sqrt_sq hc.le]; exact min_le_right _ _)
  have hrootquarter : Real.sqrt σ ≤ ε / 4 :=
    (Real.sqrt_le_sqrt hσsq).trans (by rw [Real.sqrt_sq hc.le]; exact min_le_left _ _)
  have hσquarter : σ ≤ ε / 4 := by
    have hroot1 : Real.sqrt σ ≤ 1 := by
      have hh := Real.sqrt_le_sqrt (hσhalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
      simpa only [Real.sqrt_one] using hh
    have hσroot : σ ≤ Real.sqrt σ := by
      nlinarith only [Real.sq_sqrt hσ.le, mul_nonneg (Real.sqrt_nonneg σ)
        (sub_nonneg.mpr hroot1)]
    exact hσroot.trans hrootquarter
  have hpos : 0 < entropyRigidityGoodTimeThreshold n Y ε :=
    lt_min (by norm_num) (lt_min (div_pos hσ (by positivity))
      (lt_min (div_pos hε (by positivity)) (almostRadialFullDimensionThreshold_spec n Y hσ).1))
  refine ⟨hpos, ⟨hσ, hσhalf⟩, ?_⟩
  intro δ hδ hsmall
  have hcap : δ ≤ 1 / 8 := hsmall.trans (min_le_left _ _)
  have hrest := hsmall.trans (min_le_right _ _)
  have hδσ : δ ≤ σ / (2 * m) := hrest.trans (min_le_left _ _)
  have hδG : δ ≤ ε / (72 * m ^ 2) :=
    (hrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδrad : δ ≤ almostRadialFullDimensionThreshold n Y σ :=
    (hrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨hcap, hδrad, ?_⟩
  have hB : 2 * (n : ℝ) * δ + σ ≤ 2 * σ := by
    have hh := (le_div_iff₀ (show 0 < 2 * m by positivity)).mp hδσ
    dsimp only [m] at hh
    nlinarith only [hh, hδ]
  have hH : Real.sqrt 2 * (n : ℝ) * Real.sqrt (2 * (n : ℝ) * δ + σ) ≤ ε / 4 := by
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB)
      (mul_nonneg (Real.sqrt_nonneg 2) hn)
    have heq : Real.sqrt 2 * (n : ℝ) * Real.sqrt (2 * σ) = 2 * (n : ℝ) * Real.sqrt σ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (Real.sqrt 2 * Real.sqrt 2) * (n : ℝ) * Real.sqrt σ := by ring
        _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq] at hh
    have hroot' := (le_div_iff₀ (show 0 < 8 * m by positivity)).mp hroot
    dsimp only [m] at hroot'
    nlinarith only [hh, hroot', Real.sqrt_nonneg σ]
  have hG : 18 * (n : ℝ) ^ 2 * δ ≤ ε / 4 := by
    have hh := (le_div_iff₀ (show 0 < 72 * m ^ 2 by positivity)).mp hδG
    have hnm : (n : ℝ) ^ 2 ≤ m ^ 2 := by dsimp [m]; nlinarith only [hn]
    have hh' := mul_le_mul_of_nonneg_right hnm hδ
    nlinarith only [hh, hh']
  have hQ : (2 * (n : ℝ) * δ + σ) / 4 ≤ ε / 8 := by
    linarith only [hB, hσquarter]
  linarith only [hH, hG, hQ, hε]

end RicciFlow.Bamler.Structure
