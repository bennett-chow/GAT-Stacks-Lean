/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Normed.Ring.MultiplicativeGrowth
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Multiplicative growth over an interval of real scales. -/
noncomputable section
namespace Units
open Set
variable {R : Type*} [SeminormedRing R] [NormOneClass R]

/-- Uniform comparison at scales with ratio at most q gives a power bound at
all intermediate real scales. Every comparison stays in the given interval. -/
theorem norm_and_inv_le_rpow_of_scale_transition_bounds
    (a : ℝ → Rˣ) {r₀ r₁ q ε : ℝ} (hr₀ : 0 < r₀) (hq : 1 < q) (hε : 0 ≤ ε)
    (hforward : ∀ r ∈ Icc r₀ r₁, ∀ s ∈ Icc r (min (q * r) r₁),
      ‖(a s : R) * (↑((a r)⁻¹) : R) - 1‖ ≤ ε)
    (hbackward : ∀ r ∈ Icc r₀ r₁, ∀ s ∈ Icc r (min (q * r) r₁),
      ‖(a r : R) * (↑((a s)⁻¹) : R) - 1‖ ≤ ε)
    {r : ℝ} (hr : r ∈ Icc r₀ r₁) :
    ‖(a r : R)‖ ≤ ‖(a r₀ : R)‖ * (q * (r / r₀)) ^ (ε / Real.log q) ∧
      ‖(↑((a r)⁻¹) : R)‖ ≤
        ‖(↑((a r₀)⁻¹) : R)‖ * (q * (r / r₀)) ^ (ε / Real.log q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near ((one_le_div hr₀).mpr hr.1) hq
  let s : ℕ → ℝ := fun i => min r (r₀ * q ^ i)
  have hs0 : s 0 = r₀ := by simp [s, min_eq_right hr.1]
  have hsN : s (N + 1) = r := by
    exact min_eq_left (le_of_lt ((div_lt_iff₀ hr₀).mp hN' |>.trans_eq (mul_comm _ _)))
  have hsrange (i : ℕ) : s i ∈ Icc r₀ r₁ := by
    refine ⟨le_min hr.1 ?_, (min_le_left _ _).trans hr.2⟩
    exact le_mul_of_one_le_right hr₀.le (one_le_pow₀ hq.le)
  have hstep (i : ℕ) : s (i + 1) ∈ Icc (s i) (min (q * s i) r₁) := by
    refine ⟨min_le_min_left _ ?_, le_min ?_ (hsrange (i + 1)).2⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (Nat.le_succ i)) hr₀.le
    · dsimp [s]
      rw [mul_min_of_nonneg r (r₀ * q ^ i) hq0.le]
      apply le_min
      · exact (min_le_left _ _).trans (le_mul_of_one_le_left (hr₀.trans_le hr.1).le hq.le)
      · rw [pow_succ]
        convert min_le_right r (r₀ * (q ^ i * q)) using 1
        ring
  obtain ⟨ha, hb⟩ := norm_and_inv_le_rpow_of_transition_bounds (fun i => a (s i))
    (N := N + 1) hε hq
    (fun i _ => hforward (s i) (hsrange i) (s (i + 1)) (hstep i))
    (fun i _ => hbackward (s i) (hsrange i) (s (i + 1)) (hstep i))
    (N + 1) le_rfl
  rw [hs0, hsN] at ha hb
  have hbound : (q ^ (N + 1)) ^ (ε / Real.log q) ≤
      (q * (r / r₀)) ^ (ε / Real.log q) := by
    apply Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hε (Real.log_pos hq).le)
    rw [pow_succ, mul_comm (q ^ N)]
    exact mul_le_mul_of_nonneg_left hN hq0.le
  exact ⟨ha.trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)),
    hb.trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))⟩
end Units
