/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficients of directional Fisher loss and pointed Nash entropy

The two groups of tensor indices have sizes k and 2. The hypotheses specify
the symmetrization identity and the norms of the two alternations.
We verify the Hilbert space computation, the factorial weights from the
variance identity and the recurrence for the scalar entropy coefficient.
The geometric input and the analytic asymptotics are written arguments.
-/

noncomputable section

namespace RicciFlow.Bamler.FisherJets

open scoped RealInnerProductSpace

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Read an inner product from a single squared difference. -/
-- BEGIN READER one_swap
theorem one_swap (U : E →ₗᵢ[ℝ] E) (x : E) :
    ⟪x, U x⟫ = ‖x‖ ^ 2 - ‖x - U x‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, U.norm_map]
  ring
-- END READER one_swap

/-- Two disjoint exchanges recover the inner product with the twice permuted tensor. -/
-- BEGIN READER two_swaps
theorem two_swaps (U V : E →ₗᵢ[ℝ] E) (x : E)
    (hV : Function.Involutive V) (hc : Function.Commute U V)
    {A B : ℝ} (hU : ‖x - U x‖ ^ 2 = A) (hv : ‖x - V x‖ ^ 2 = A)
    (hB : ‖(x - V x) - U (x - V x)‖ ^ 2 = B) :
    ⟪x, U (V x)⟫ = ‖x‖ ^ 2 - A + B / 4 := by
  have h₁ : ⟪V x, U x⟫ = ⟪x, U (V x)⟫ := by
    rw [← V.inner_map_map (V x) (U x), hV, hc x]
  have h₂ : ⟪V x, U (V x)⟫ = ⟪x, U x⟫ := by
    rw [hc x, V.inner_map_map]
  have h := one_swap U (x - V x)
  rw [hB, hv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h₁, h₂] at h
  have h' := one_swap U x
  rw [hU] at h'
  linarith
-- END READER two_swaps

private theorem offDiag {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (i : Fin k) :
    (∑ _j ∈ Finset.univ.erase i, a) = ((k : ℝ) - 1) * a := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one]

/-- Test the zero total symmetrization against the original vector. -/
-- BEGIN READER exchange_norm
theorem exchange_norm {k : ℕ} (hk : 1 ≤ k) (U V : Fin k → E →ₗᵢ[ℝ] E) (x : E)
    (hinv : ∀ j, Function.Involutive (V j))
    (hc : ∀ i j, i ≠ j → Function.Commute (U i) (V j))
    (hs : (2 : ℝ) • x + (2 : ℝ) • (∑ i, (U i x + V i x)) +
      (∑ i, ∑ j ∈ Finset.univ.erase i, U i (V j x)) = 0)
    {A B : ℝ} (ha : ∀ i, ‖x - U i x‖ ^ 2 = A) (hb : ∀ j, ‖x - V j x‖ ^ 2 = A)
    (hd : ∀ i j, i ≠ j → ‖(x - V j x) - U i (x - V j x)‖ ^ 2 = B) :
    ‖x‖ ^ 2 = k / ((k : ℝ) + 2) * A -
      k * ((k : ℝ) - 1) / (4 * (k + 1 : ℝ) * (k + 2)) * B := by
  have h₁ (i : Fin k) : ⟪x, U i x + V i x⟫ = 2 * ‖x‖ ^ 2 - A := by
    rw [inner_add_right, one_swap, one_swap, ha, hb]
    ring
  have h₂ (i : Fin k) :
      ⟪x, ∑ j ∈ Finset.univ.erase i, U i (V j x)⟫ =
        ((k : ℝ) - 1) * (‖x‖ ^ 2 - A + B / 4) := by
    rw [inner_sum, ← offDiag hk _ i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    exact two_swaps _ _ x (hinv j) (hc i j hij) (ha i) (hb j) (hd i j hij)
  have h := congrArg (fun y : E ↦ ⟪x, y⟫) hs
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sum, inner_sum, real_inner_self_eq_norm_sq, inner_zero_right] at h
  simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hpos : 0 < (k : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hk
  field_simp
  linarith
-- END READER exchange_norm

end Exchange

/-- Weight multiplying the squared j-th spatial derivative of the output. -/
def weight (j : ℕ) : ℝ := 2 ^ (j - 1) / (j.factorial : ℝ)

/-- The time derivative of the next weight cancels twice the present weight. -/
-- BEGIN READER weight_step
theorem weight_step {j : ℕ} (hj : 1 ≤ j) :
    ((j : ℝ) + 1) * weight (j + 1) = 2 * weight j := by
  cases j with
  | zero => exact absurd hj (by decide)
  | succ j =>
    unfold weight
    rw [Nat.factorial_succ (j + 1)]
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_succ]
    rw [pow_succ]
    have hp : 0 < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
-- END READER weight_step

/-- Cancellation for a finite list of iterated gradient values. -/
-- BEGIN READER variance_sum
theorem variance_sum (G : ℕ → ℝ) (h : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (((i : ℝ) + 1) * weight (i + 1) * h ^ i * G (i + 1) -
      2 * weight (i + 1) * h ^ (i + 1) * G (i + 2))) =
    G 1 - 2 * weight (m + 1) * h ^ (m + 1) * G (m + 2) := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show ((↑(m + 1) : ℝ) + 1) * weight (m + 1 + 1) =
      2 * weight (m + 1) from weight_step (Nat.succ_pos m)]
    ring
-- END READER variance_sum

/-- The squared tensor norm for r derivatives of curvature in one direction. -/
def cost (r : ℕ) (A B : ℝ) : ℝ :=
  ((r : ℝ) + 1) / (r + 3) * A - (r + 1 : ℝ) * r / (4 * (r + 2) * (r + 3)) * B

/-- The coefficient of the directional deficit in the normalized Fisher form. -/
def loss (r : ℕ) (A B : ℝ) : ℝ := weight (r + 3) * cost r A B

/-- The coefficient of the trace after summing over the gradient direction. -/
def traceWeight (r : ℕ) : ℝ :=
  2 ^ r * (3 * (r : ℝ) + 8) / (r.factorial * (r + 2 : ℝ) ^ 2 * (r + 3 : ℝ) ^ 2)

/-- The coefficient of minus the pointed Nash entropy. -/
def entropyWeight (r : ℕ) : ℝ :=
  2 ^ r / (2 * (r.factorial : ℝ) * (r + 3 : ℝ) ^ 2)

/-- Bounds using only the two choices of a single alternation and the triangle inequality. -/
-- BEGIN READER cost_bounds
theorem cost_bounds (r : ℕ) {A B : ℝ} (hb : 0 ≤ B) (hc : B ≤ 4 * A) :
    2 * ((r : ℝ) + 1) / ((r + 2 : ℝ) * (r + 3)) * A ≤ cost r A B ∧
    cost r A B ≤ ((r : ℝ) + 1) / (r + 3) * A := by
  unfold cost
  constructor
  · have h := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (r : ℝ) by positivity)
    field_simp
    linarith
  · exact sub_le_self _ (by positivity)
-- END READER cost_bounds

/-- The curvature term and the next directional term. -/
-- BEGIN READER first_losses
theorem first_losses (A B : ℝ) :
    loss 0 A B = 2 * A / 9 ∧ loss 1 A B = A / 6 - B / 72 := by
  norm_num [loss, weight, cost, Nat.factorial]
  constructor <;> ring
-- END READER first_losses

/-- The two curvature derivative contractions have the same trace for positive order. -/
-- BEGIN READER trace_loss
theorem trace_loss (r : ℕ) (A : ℝ) :
    loss r A A = traceWeight r * A := by
  have hp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold loss weight cost traceWeight
  rw [Nat.factorial_succ (r + 2), Nat.factorial_succ (r + 1), Nat.factorial_succ r]
  rw [show r + 3 - 1 = r + 2 from rfl, pow_add]
  push_cast
  field_simp
  ring
-- END READER trace_loss

/-- The source heat equation at order two. -/
-- BEGIN READER entropy_base
theorem entropy_base :
    2 * entropyWeight 0 = traceWeight 0 / 2 ∧ entropyWeight 0 = 1 / 18 := by
  norm_num [entropyWeight, traceWeight]
-- END READER entropy_base

/-- The coefficient has two sources, the new trace term and the evolution of the last term. -/
-- BEGIN READER entropy_step
theorem entropy_step (r : ℕ) :
    ((r : ℝ) + 3) * entropyWeight (r + 1) =
      traceWeight (r + 1) / 2 + 2 * entropyWeight r := by
  have hp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold entropyWeight traceWeight
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring
-- END READER entropy_step

/-- The recurrence determines all the leading coefficients uniquely. -/
-- BEGIN READER entropy_formula
theorem entropy_formula (b : ℕ → ℝ) (h0 : 2 * b 0 = traceWeight 0 / 2)
    (h : ∀ r : ℕ, ((r : ℝ) + 3) * b (r + 1) = traceWeight (r + 1) / 2 + 2 * b r)
    (r : ℕ) :
    b r = 2 ^ r / (2 * (r.factorial : ℝ) * (r + 3 : ℝ) ^ 2) := by
  change b r = entropyWeight r
  induction r with
  | zero => linarith [entropy_base.1]
  | succ r ih =>
    apply mul_left_cancel₀ (show (r : ℝ) + 3 ≠ 0 by positivity)
    rw [h, ih, entropy_step]
-- END READER entropy_formula

/-- Differentiating the entropy multiplied by the age supplies one further factor. -/
-- BEGIN READER w_weight
theorem w_weight (r : ℕ) :
    ((r : ℝ) + 3) * entropyWeight r = 2 ^ r / (2 * (r.factorial : ℝ) * (r + 3 : ℝ)) := by
  have hp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold entropyWeight
  field_simp
-- END READER w_weight

/-- Keep the leading square in both terms when differentiating the variance correction. -/
-- BEGIN READER barrier_sign
theorem barrier_sign {C D w a Q Z G B : ℝ} (m : ℕ)
    (hc : 0 ≤ C) (hd : 0 < D) (hw : 0 < w) (ha : 0 ≤ a)
    (hq : 0 ≤ Q) (hz : 0 ≤ Z) (hg : Z - C * Q ≤ G) (hb : B ≤ Z + C * Q)
    (hD : 2 * (w + 1) * C ≤ D) (hs : D * a ≤ min 1 w) :
    -2 * w * G - D * ((m : ℝ) + 1) * Q + 2 * D * a * B ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ 2 * w by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * D * a by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (le_trans hs (min_le_right _ _)) hz
  have h₄ := mul_le_mul_of_nonneg_right (le_trans hs (min_le_left _ _)) (mul_nonneg hc hq)
  have h₅ := mul_le_mul_of_nonneg_right hD hq
  have h₆ : 0 ≤ D * (m : ℝ) * Q := by positivity
  linarith
-- END READER barrier_sign


end RicciFlow.Bamler.FisherJets
