/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularExponentialCollar

/-! Numerical annular cutoff parameters depending only on dimension. -/
noncomputable section
open Set
namespace DifferentialGeometry.Analysis

/-- Positive Poisson forcing chosen below the normalized exponential barrier forcing. -/
def annularCutoffForcing (n : ℕ) : ℝ :=
  let A := 3 * ((n - 1 : ℕ) : ℝ) + 1
  (A * Real.exp (-A * 2) / (Real.exp (-A) - Real.exp (-A * 2))) / 2

/-- The coefficient of the capped quadratic outer comparison. -/
def annularCutoffGap (n : ℕ) : ℝ :=
  min (annularCutoffForcing n / (2 * (8 * ((n - 1 : ℕ) : ℝ) + 2))) (1 / 2)

/-- The forcing and quadratic gap are positive and satisfy the comparison inequalities. -/
theorem annular_cutoff_forcing_gap_properties (n : ℕ) :
    0 < annularCutoffForcing n ∧
      annularCutoffForcing n ≤ (3 * ((n - 1 : ℕ) : ℝ) + 1) *
        Real.exp (-(3 * ((n - 1 : ℕ) : ℝ) + 1) * 2) /
          (Real.exp (-(3 * ((n - 1 : ℕ) : ℝ) + 1)) -
            Real.exp (-(3 * ((n - 1 : ℕ) : ℝ) + 1) * 2)) ∧
      0 < annularCutoffGap n ∧ annularCutoffGap n ≤ 1 / 2 ∧
      annularCutoffGap n * (8 * ((n - 1 : ℕ) : ℝ) + 2) ≤
        annularCutoffForcing n := by
  have hδ := (annular_exponential_profile_properties (Nat.cast_nonneg (n - 1))
    (by norm_num : (1 : ℝ) < 2)).1
  have hf : 0 < annularCutoffForcing n := by
    exact half_pos hδ
  have hC : 0 < 8 * ((n - 1 : ℕ) : ℝ) + 2 := by positivity
  have hgap : 0 < annularCutoffGap n :=
    lt_min (div_pos hf (mul_pos (by norm_num) hC)) (by norm_num)
  refine ⟨hf, (half_le_self hδ.le), hgap, min_le_right _ _, ?_⟩
  have hh := mul_le_mul_of_nonneg_right (min_le_left
    (annularCutoffForcing n / (2 * (8 * ((n - 1 : ℕ) : ℝ) + 2))) (1 / 2)) hC.le
  change annularCutoffGap n * _ ≤ _ at hh
  have heq : annularCutoffForcing n / (2 * (8 * ((n - 1 : ℕ) : ℝ) + 2)) *
      (8 * ((n - 1 : ℕ) : ℝ) + 2) = annularCutoffForcing n / 2 := by
    field_simp
  rw [heq] at hh
  exact hh.trans (half_le_self hf.le)

private theorem exists_cutoff_profile_collar (n : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ r ∈ Icc 1 (1 + η),
      1 - annularCutoffGap n / 8 ≤
        annularExponentialProfile (3 * ((n - 1 : ℕ) : ℝ) + 1) 2 r := by
  apply exists_annular_exponential_inner_collar (Nat.cast_nonneg _)
  have hc := (annular_cutoff_forcing_gap_properties n).2.2.1
  linarith

/-- A numerical inner collar chosen once for each dimension, independently of geometry. -/
def annularCutoffCollar (n : ℕ) : ℝ :=
  min ((exists_cutoff_profile_collar n).choose / 2) (1 / 8)

/-- The chosen collar lies below one quarter and has the required inner height. -/
theorem annular_cutoff_collar_properties (n : ℕ) :
    0 < annularCutoffCollar n ∧ annularCutoffCollar n < 1 / 4 ∧
      ∀ r ∈ Icc 1 (1 + annularCutoffCollar n),
        1 - annularCutoffGap n / 8 ≤
          annularExponentialProfile (3 * ((n - 1 : ℕ) : ℝ) + 1) 2 r := by
  obtain ⟨hp, _, hh⟩ := (exists_cutoff_profile_collar n).choose_spec
  refine ⟨lt_min (half_pos hp) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro r hr
  apply hh r ⟨hr.1, ?_⟩
  have hle : annularCutoffCollar n ≤ (exists_cutoff_profile_collar n).choose :=
    (min_le_left _ _).trans (half_le_self hp.le)
  linarith [hr.2]
end DifferentialGeometry.Analysis
