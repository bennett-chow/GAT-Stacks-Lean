/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # One-sided Gaussian bounds give boundedness and uniform spatial decay -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration

/-- One positive Gaussian envelope controls a family from above globally and
uniformly by every positive error outside a sufficiently large distance level. -/
theorem gaussian_upper_bounded_and_decay
    {X J : Type*} (u : J → X → ℝ) (d : X → ℝ) (S : Set J) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hu : ∀ t ∈ S, ∀ x, u t x ≤ C * Real.exp (-(d x) ^ 2 / c)) :
    (∀ t ∈ S, ∀ x, u t x ≤ C) ∧
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ S, ∀ x, R ≤ d x → u t x ≤ ε := by
  refine ⟨?_, ?_⟩
  · intro t ht x
    apply (hu t ht x).trans
    have he : Real.exp (-(d x) ^ 2 / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hC
  · intro ε hε
    have hp : Tendsto (fun r : ℝ => r ^ 2 / c) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hc).mpr (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have he : Tendsto (fun r : ℝ => C * Real.exp (-r ^ 2 / c)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hp).const_mul C
    obtain ⟨R, hR⟩ := eventually_atTop.1 (he.eventually (Iio_mem_nhds hε))
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro t ht x hx
    exact (hu t ht x).trans (hR (d x) ((le_max_left _ _).trans hx)).le

/-- Compact cutoffs equal to one on growing distance levels approximate a
function from below up to an arbitrarily small constant error, provided only
that the function has a vanishing one-sided upper tail. -/
theorem eventually_le_cutoff_mul_add_of_upper_decay
    {X : Type*} (u d : X → ℝ) (χ : ℕ → X → ℝ)
    (hχ : ∀ j x, χ j x ∈ Icc 0 1)
    (hone : ∀ (j : ℕ) x, d x ≤ (j : ℝ) + 1 → χ j x = 1)
    (htail : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ x, R ≤ d x → u x ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x, u x ≤ χ j x * u x + ε := by
  obtain ⟨R, hR⟩ := htail ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with j hj
  intro x
  by_cases hx : d x ≤ (j : ℝ) + 1
  · rw [hone j x hx, one_mul]
    exact le_add_of_nonneg_right hε.le
  · have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
    have hux := hR x (by linarith only [hN, hNj, not_le.mp hx])
    have hprod := mul_le_mul_of_nonneg_left hux (sub_nonneg.mpr (hχ j x).2)
    have hsmall := mul_nonneg (hχ j x).1 hε.le
    nlinarith only [hprod, hsmall]

end RicciFlow.Analysis.Integration
