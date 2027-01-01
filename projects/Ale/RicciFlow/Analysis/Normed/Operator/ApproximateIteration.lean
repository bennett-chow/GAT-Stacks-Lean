/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Error propagation for approximate linear iteration -/

namespace ContinuousLinearMap
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Uniform one-step residuals propagate by the finite geometric sum of an
operator norm bound. Only the steps preceding the requested index are needed. -/
theorem norm_sub_pow_apply_le_geom_sum_of_residual_le
    (A : E →L[𝕜] E) (u : ℕ → E) {q ε : ℝ} (hq : 0 ≤ q) (hA : ‖A‖ ≤ q)
    (n : ℕ) (hstep : ∀ k < n, ‖u (k + 1) - A (u k)‖ ≤ ε) :
    ‖u n - (A ^ n) (u 0)‖ ≤ ε * ∑ i ∈ Finset.range n, q ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have heq : u (n + 1) - (A ^ (n + 1)) (u 0) =
        (u (n + 1) - A (u n)) + A (u n - (A ^ n) (u 0)) := by
      rw [pow_succ', mul_apply_eq_comp, map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖u (n + 1) - A (u n)‖ + ‖A (u n - (A ^ n) (u 0))‖ := norm_add_le _ _
      _ ≤ ε + q * ‖u n - (A ^ n) (u 0)‖ :=
        add_le_add (hstep n (Nat.lt_succ_self n))
          ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      _ ≤ ε + q * (ε * ∑ i ∈ Finset.range n, q ^ i) := by gcongr
      _ = ε * ∑ i ∈ Finset.range (n + 1), q ^ i := by rw [geom_sum_succ]; ring

end ContinuousLinearMap
