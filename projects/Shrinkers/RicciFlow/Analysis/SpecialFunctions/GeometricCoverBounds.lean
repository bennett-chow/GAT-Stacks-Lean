/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecialFunctions.PolynomialGeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Geometric scale selection and covering exponents -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Analysis

/-- A contraction selected before the number of scales or stratum dimension. -/
def geometricContraction (C ε : ℝ) : ℝ :=
  min (1 / 2) ((max 1 C) ^ (-2 / ε))

/-- Any fixed per-step coefficient is absorbed by this contraction. -/
theorem geometricContraction_spec (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    geometricContraction C ε ∈ Ioc (0 : ℝ) (1 / 2) ∧
      C ≤ (geometricContraction C ε) ^ (-ε / 2) := by
  let A := max 1 C
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let σ := min (1 / 2) (A ^ (-2 / ε))
  have hσ : 0 < σ := lt_min (by norm_num) (Real.rpow_pos_of_pos hA _)
  refine ⟨⟨hσ, min_le_left _ _⟩, (le_max_right 1 C).trans ?_⟩
  calc
    A = (A ^ (-2 / ε)) ^ (-ε / 2) := by
      rw [← Real.rpow_mul hA.le, show (-2 / ε) * (-ε / 2) = 1 by field_simp, Real.rpow_one]
    _ ≤ σ ^ (-ε / 2) :=
      Real.rpow_le_rpow_of_nonpos hσ (min_le_right _ _) (by linarith only [hε])

/-- Every target below one lies between successive contracting powers;
the upper inequality is strict, including when the target is a power. -/
theorem exists_geometric_scale_bracket {σ τ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    ∃ m : ℕ, σ ^ (m + 1) ≤ τ ∧ τ < σ ^ m := by
  have hex : ∃ n : ℕ, σ ^ n ≤ τ :=
    (exists_pow_lt_of_lt_one hτ.1 hσ.2).imp (fun _ hn => hn.le)
  let n := Nat.find hex
  have hn : 0 < n := by
    by_contra hh
    have hz : n = 0 := by omega
    have hf := Nat.find_spec hex
    change σ ^ n ≤ τ at hf
    rw [hz, pow_zero] at hf
    exact (not_le_of_gt hτ.2) hf
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨m, ?_, ?_⟩
  · have hf : σ ^ n ≤ τ := Nat.find_spec hex
    simpa only [hm, Nat.succ_eq_add_one] using hf
  · exact lt_of_not_ge (Nat.find_min hex (by change m < n; omega))

/-- A polynomial number of patterns and per-step coefficient C give
the final k+epsilon power, uniformly in k and the number of steps. -/
theorem polynomial_geometric_cover_bound (q k m : ℕ) {σ τ ε C : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hτ : 0 < τ) (hε : 0 < ε)
    (hτm : τ ≤ σ ^ m) (hC : C ≤ σ ^ (-ε / 2)) :
    ((m : ℝ) + 1) ^ q * (max 1 (C * (σ⁻¹) ^ k)) ^ m ≤
      polynomialGeometricBound q (σ ^ (ε / 2)) * τ ^ (-(k : ℝ) - ε) := by
  let θ := σ ^ (ε / 2)
  let G := max 1 (C * (σ⁻¹) ^ k)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hσ.1 _, Real.rpow_lt_one hσ.1.le hσ.2 (half_pos hε)⟩
  have hG : 0 ≤ G := zero_le_one.trans (le_max_left _ _)
  have hGbound : G ≤ σ ^ (-(k : ℝ) - ε / 2) := by
    apply max_le
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ.1 hσ.2.le
        (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε])
    · calc
        C * (σ⁻¹) ^ k ≤ σ ^ (-ε / 2) * (σ⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hC (pow_nonneg (inv_nonneg.mpr hσ.1.le) _)
        _ = σ ^ (-(k : ℝ) - ε / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hσ.1]
          congr 1
          ring
  have hdiv : G / θ ≤ σ ^ (-(k : ℝ) - ε) := by
    calc
      G / θ ≤ σ ^ (-(k : ℝ) - ε / 2) / θ := div_le_div_of_nonneg_right hGbound hθ.1.le
      _ = σ ^ (-(k : ℝ) - ε) := by
        dsimp only [θ]
        rw [← Real.rpow_sub hσ.1]
        congr 1
        ring
  have hpow : (G / θ) ^ m ≤ τ ^ (-(k : ℝ) - ε) := by
    calc
      (G / θ) ^ m ≤ (σ ^ (-(k : ℝ) - ε)) ^ m :=
        pow_le_pow_left₀ (div_nonneg hG hθ.1.le) hdiv _
      _ = (σ ^ m) ^ (-(k : ℝ) - ε) := by
        rw [← Real.rpow_mul_natCast hσ.1.le, mul_comm, Real.rpow_natCast_mul hσ.1.le]
      _ ≤ τ ^ (-(k : ℝ) - ε) :=
        Real.rpow_le_rpow_of_nonpos hτ hτm
          (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε])
  exact (polynomial_mul_pow_le q m hθ hG).trans
    (mul_le_mul_of_nonneg_left hpow (polynomialGeometricBound_pos q hθ.1.le).le)

end RicciFlow.Analysis
