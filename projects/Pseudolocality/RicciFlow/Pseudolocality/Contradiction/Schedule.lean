/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The prescribed pseudolocality contradiction schedule

The spatial scale and the allowed duration remain distinct. The schedule fixes
one positive cutoff width, while the selection radii diverge and spatial scales
vanish. None of these choices depend on an individual counterexample.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.Pseudolocality.Contradiction

/-- Internal coefficient, chosen before the counterexamples. -/
def internalCoefficient (n : ℕ) (a : ℝ) : ℝ := min a (1 / (100 * (n : ℝ) ^ 2))

/-- Prescribed isoperimetric deficit. -/
def deficit (i : ℕ) : ℝ := 1 / ((i : ℝ) + 2)

/-- Prescribed universal spatial radius; each actual duration may be shorter. -/
def spatialScale (n : ℕ) (Γ : ℝ) (i : ℕ) : ℝ :=
  1 / (6700 * Γ * (n : ℝ) ^ 2 * ((i : ℝ) + 1))

/-- Selection radius parameter, tending to infinity. -/
def selectionRadius (n : ℕ) (Γ : ℝ) (i : ℕ) : ℝ :=
  67 * Γ * (n : ℝ) * ((i : ℝ) + 1)

/-- The internal coefficient satisfies all later strict smallness requirements. -/
theorem internalCoefficient_bounds {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < internalCoefficient n a ∧ internalCoefficient n a ≤ a ∧
      internalCoefficient n a ≤ 1 ∧
      internalCoefficient n a < 1 / (13 * ((n : ℝ) - 1) * Real.sqrt n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (n : ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hsqrt0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hden : 0 < 13 * ((n : ℝ) - 1) * Real.sqrt n :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hsqrt0
  have hdenlt : 13 * ((n : ℝ) - 1) * Real.sqrt n < 100 * (n : ℝ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 13 * ((n : ℝ) - 1) by linarith)
    nlinarith
  refine ⟨lt_min ha (by positivity), min_le_left _ _, ?_, ?_⟩
  · exact (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by nlinarith))
  · exact (min_le_right _ _).trans_lt ((one_div_lt_one_div (by positivity) hden).mpr hdenlt)

/-- Every prescribed pair of universal constants is admissible, including index zero. -/
theorem schedule_bounds {n : ℕ} (hn : 2 ≤ n) {Γ : ℝ} (hΓ : 1 ≤ Γ) (i : ℕ) :
    0 < deficit i ∧ deficit i < 1 ∧
      0 < spatialScale n Γ i ∧ spatialScale n Γ i ≤ 1 ∧
      67 * Γ * (n : ℝ) ≤ selectionRadius n Γ i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hΓ0 : 0 < Γ := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hbase : 1 ≤ 6700 * Γ * (n : ℝ) ^ 2 := by
    have hsq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hΓ (sq_nonneg (n : ℝ))
    nlinarith
  have hden : 1 ≤ 6700 * Γ * (n : ℝ) ^ 2 * ((i : ℝ) + 1) :=
    by nlinarith [mul_nonneg (show 0 ≤ 6700 * Γ * (n : ℝ) ^ 2 by positivity) hi]
  refine ⟨by dsimp [deficit]; positivity, ?_, by dsimp [spatialScale]; positivity, ?_, ?_⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · exact (div_le_one (by positivity)).mpr hden
  · dsimp [selectionRadius]
    nlinarith [mul_nonneg (show 0 ≤ 67 * Γ * (n : ℝ) by positivity) hi]

/-- The cutoff width is independent of the index and has a strict interior margin. -/
theorem schedule_cutoff_width {n : ℕ} (hn : 2 ≤ n) {Γ : ℝ} (hΓ : 1 ≤ Γ) (i : ℕ) :
    10 * selectionRadius n Γ i * spatialScale n Γ i = 1 / (10 * (n : ℝ)) ∧
      20 * selectionRadius n Γ i * spatialScale n Γ i = 1 / (5 * (n : ℝ)) ∧
      1 / (5 * (n : ℝ)) < 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hΓ0 : Γ ≠ 0 := by linarith
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · dsimp [selectionRadius, spatialScale]
    field_simp
    ring
  constructor
  · dsimp [selectionRadius, spatialScale]
    field_simp
    ring
  · exact (div_lt_one (by positivity)).mpr (by linarith)

/-- The prescribed deficits and spatial scales vanish while selection radii diverge. -/
theorem schedule_limits {n : ℕ} (hn : 2 ≤ n) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    Tendsto deficit atTop (𝓝 0) ∧ Tendsto (spatialScale n Γ) atTop (𝓝 0) ∧
      Tendsto (selectionRadius n Γ) atTop atTop := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < 67 * Γ * (n : ℝ) := by positivity
  have ht : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · change Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0)
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  · have h := (tendsto_inv_atTop_zero.comp ht).const_mul
      (1 / (6700 * Γ * (n : ℝ) ^ 2))
    change Tendsto (fun i : ℕ => 1 / (6700 * Γ * (n : ℝ) ^ 2 * ((i : ℝ) + 1)))
      atTop (𝓝 0)
    simpa only [mul_zero, one_div, mul_inv, Function.comp_def] using h
  · exact ht.const_mul_atTop hc

end RicciFlow.Pseudolocality.Contradiction
