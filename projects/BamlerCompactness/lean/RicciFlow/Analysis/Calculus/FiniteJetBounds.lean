/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bounds for finite jets of sums and products

The estimates retain the size of each factor. In particular a small coefficient
jet gives a small product jet, as required for continuity of differential operators.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform bounds through order m give the finite Leibniz bound 2^m C D.
The functions need only be C^m on the stated open domain. -/
theorem norm_iteratedFDeriv_mul_le_of_jet_bounds
    {s : Set E} (hs : IsOpen s) (m : ℕ) {u v : E → ℝ}
    (hu : ContDiffOn ℝ m u s) (hv : ContDiffOn ℝ m v s)
    {x : E} (hx : x ∈ s) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCu : ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j u x‖ ≤ C)
    (hDv : ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j v x‖ ≤ D)
    (q : ℕ) (hq : q ≤ m) :
    ‖iteratedFDeriv ℝ q (fun y => u y * v y) x‖ ≤ (2 : ℝ) ^ m * C * D := by
  have hprod := norm_iteratedFDerivWithin_mul_le hu hv hs.uniqueDiffOn hx
    (show (q : ℕ∞ω) ≤ m by exact_mod_cast hq)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hprod
  have hchoose : (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)) = (2 : ℝ) ^ q := by
    exact_mod_cast Nat.sum_range_choose q
  calc
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i u x‖ * ‖iteratedFDeriv ℝ (q - i) v x‖ := hprod
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i ≤ m := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hq
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hCu i him) (Nat.cast_nonneg _))
        (hDv (q - i) ((Nat.sub_le q i).trans hq))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (2 : ℝ) ^ q * C * D := by rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]
    _ ≤ (2 : ℝ) ^ m * C * D := by
      gcongr
      norm_num

/-- Pointwise finite jet bounds sum over any finite family on an open domain. -/
theorem norm_iteratedFDeriv_sum_le_of_bounds
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) (q : ℕ) (a : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ a, ContDiffOn ℝ q (f i) s) {x : E} (hx : x ∈ s)
    {B : ι → ℝ} (hB : ∀ i ∈ a, ‖iteratedFDeriv ℝ q (f i) x‖ ≤ B i) :
    ‖iteratedFDeriv ℝ q (fun y => ∑ i ∈ a, f i y) x‖ ≤ ∑ i ∈ a, B i := by
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (hf i hi).contDiffAt (hs.mem_nhds hx))]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB)
