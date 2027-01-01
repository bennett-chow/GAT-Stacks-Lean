/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Summing area-volume inequalities without finiteness assumptions -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal BigOperators
namespace RicciFlow.Analysis.Inequalities

private theorem rpow_sum_le {ι : Type*} (s : Finset ι) (v : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, v i) ^ p ≤ ∑ i ∈ s, (v i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right ih _)

/-- If each component satisfies an n-dimensional area-volume inequality, their
total areas and volumes satisfy the same inequality. Zero and infinite values
are retained in extended nonnegative arithmetic. -/
theorem isoperimetric_inequality_sum {ι : Type*} (s : Finset ι)
    (A V : ι → ℝ≥0∞) (k : ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i ∈ s, k * V i ^ (n - 1) ≤ A i ^ n) :
    k * (∑ i ∈ s, V i) ^ (n - 1) ≤ (∑ i ∈ s, A i) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  let q : ℝ := (n : ℝ)⁻¹
  let p : ℝ := (n - 1 : ℕ) * q
  have hq : 0 < q := inv_pos.mpr hn0
  have hp : 0 < p := mul_pos hm0 hq
  have hp1 : p ≤ 1 := by
    dsimp [p, q]
    rw [← div_eq_mul_inv, div_le_one hn0]
    exact_mod_cast Nat.sub_le n 1
  have hroot (i : ι) (hi : i ∈ s) : k ^ q * V i ^ p ≤ A i := by
    have hh := (ENNReal.rpow_le_rpow_iff hq).mpr (h i hi)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_natCast (V i) (n - 1), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast (A i) n, ← ENNReal.rpow_mul] at hh
    simpa only [q, mul_inv_cancel₀ hn0.ne', ENNReal.rpow_one] using hh
  have hs : k ^ q * (∑ i ∈ s, V i) ^ p ≤ ∑ i ∈ s, A i := by
    calc
      _ ≤ k ^ q * (∑ i ∈ s, (V i) ^ p) :=
        mul_le_mul_right (rpow_sum_le s V hp hp1) _
      _ = ∑ i ∈ s, k ^ q * V i ^ p := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum hroot
  have hh := (ENNReal.rpow_le_rpow_iff hn0).mpr hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ hn0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hh
  have hqn : q * n = 1 := inv_mul_cancel₀ hn0.ne'
  have hpn : p * n = (n - 1 : ℕ) := by dsimp [p]; rw [mul_assoc, hqn, mul_one]
  simpa only [hqn, hpn, ENNReal.rpow_one, ENNReal.rpow_natCast] using hh

end RicciFlow.Analysis.Inequalities
