/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A closed bootstrap for two coupled scalar recurrences

An initial smallness inequality controls both sequences simultaneously. The
finite-horizon theorem requires only the recurrences already constructed;
no a priori uniform bound or convergence is assumed.
-/

open Finset
namespace Real

private theorem recurrence_exp_bound_up_to {t u : ℕ → ℝ} {K : ℝ} {N : ℕ}
    (ht0 : 0 ≤ t 0) (hK : 0 ≤ K) (hu : ∀ j ≤ N, 0 ≤ u j)
    (ht : ∀ j < N, t (j + 1) ≤ (1 + K * u j) * t j) :
    ∀ j ≤ N, t j ≤ t 0 * exp (K * ∑ i ∈ range j, u i) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hju : 0 ≤ K * u j := mul_nonneg hK (hu j (by omega))
    calc
      t (j + 1) ≤ (1 + K * u j) * t j := ht j (by omega)
      _ ≤ (1 + K * u j) * (t 0 * exp (K * ∑ i ∈ range j, u i)) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ ≤ exp (K * u j) * (t 0 * exp (K * ∑ i ∈ range j, u i)) := by
        apply mul_le_mul_of_nonneg_right
        · simpa only [add_comm] using add_one_le_exp (K * u j)
        · positivity
      _ = t 0 * exp (K * ∑ i ∈ range (j + 1), u i) := by
        rw [sum_range_succ, mul_add, exp_add]
        ring

/-- The initial scalar bootstrap condition closes the coupled recurrence on
any finite horizon. In particular, no uniform bound for t is an input. -/
theorem coupled_recurrence_bounds_up_to {t u : ℕ → ℝ} {K q : ℝ} {N : ℕ}
    (ht0 : 0 ≤ t 0) (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ j ≤ N, 0 ≤ u j)
    (hu_step : ∀ j < N, u (j + 1) ≤ K * t j * u j)
    (ht_step : ∀ j < N, t (j + 1) ≤ (1 + K * u j) * t j)
    (hsmall : K * (t 0 * exp (K * (u 0 / (1 - q)))) ≤ q) :
    ∀ j ≤ N, u j ≤ q ^ j * u 0 ∧
      (∑ i ∈ range j, u i) ≤ u 0 / (1 - q) ∧
      t j ≤ t 0 * exp (K * ∑ i ∈ range j, u i) ∧
      t j ≤ t 0 * exp (K * (u 0 / (1 - q))) := by
  have htexp := recurrence_exp_bound_up_to ht0 hK hu ht_step
  have hseries := (summable_geometric_of_lt_one hq hq1).mul_right (u 0)
  have htotal : (∑' i : ℕ, q ^ i * u 0) = u 0 / (1 - q) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
    ring
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hsum : (∑ i ∈ range j, u i) ≤ u 0 / (1 - q) := calc
      _ ≤ ∑ i ∈ range j, q ^ i * u 0 := sum_le_sum fun i hi =>
        (ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj)).1
      _ ≤ ∑' i : ℕ, q ^ i * u 0 := hseries.sum_le_tsum _ (fun _ _ =>
        mul_nonneg (pow_nonneg hq _) (hu 0 (Nat.zero_le _)))
      _ = _ := htotal
    have htbound : t j ≤ t 0 * exp (K * (u 0 / (1 - q))) :=
      (htexp j hj).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hK)) ht0)
    refine ⟨?_, hsum, htexp j hj, htbound⟩
    apply le_geom hq j
    intro i hij
    have hi := ih i hij (by omega)
    have hKi : K * t i ≤ q :=
      (mul_le_mul_of_nonneg_left hi.2.2.2 hK).trans hsmall
    exact (hu_step i (by omega)).trans
      (mul_le_mul_of_nonneg_right hKi (hu i (by omega)))

/-- The same initial bootstrap gives actual geometric decay and summability
for the infinite coupled recurrence. -/
theorem coupled_recurrence_bounds {t u : ℕ → ℝ} {K q : ℝ}
    (ht0 : 0 ≤ t 0) (hK : 0 ≤ K) (hq : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ j, 0 ≤ u j)
    (hu_step : ∀ j, u (j + 1) ≤ K * t j * u j)
    (ht_step : ∀ j, t (j + 1) ≤ (1 + K * u j) * t j)
    (hsmall : K * (t 0 * exp (K * (u 0 / (1 - q)))) ≤ q) :
    (∀ j, u j ≤ q ^ j * u 0 ∧
      (∑ i ∈ range j, u i) ≤ u 0 / (1 - q) ∧
      t j ≤ t 0 * exp (K * ∑ i ∈ range j, u i) ∧
      t j ≤ t 0 * exp (K * (u 0 / (1 - q)))) ∧
      Summable u ∧ (∑' j, u j) ≤ u 0 / (1 - q) := by
  have hbounds (j : ℕ) := coupled_recurrence_bounds_up_to (N := j) ht0 hK hq hq1
    (fun i _ => hu i) (fun i _ => hu_step i) (fun i _ => ht_step i) hsmall j le_rfl
  have hgeo := (summable_geometric_of_lt_one hq hq1).mul_right (u 0)
  have hsum : Summable u := hgeo.of_nonneg_of_le hu (fun j => (hbounds j).1)
  refine ⟨hbounds, hsum, ?_⟩
  calc
    (∑' j, u j) ≤ ∑' j, q ^ j * u 0 :=
      hsum.tsum_le_tsum (fun j => (hbounds j).1) hgeo
    _ = u 0 / (1 - q) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq hq1]
      ring

/-- The dyadic smallness condition used by a gauge correction iteration gives
all scalar bounds, including strict invertibility control for each correction.
The geometric existence and preservation of the correction envelope are separate. -/
theorem gauge_recurrence_bounds {t u δ : ℕ → ℝ} {K η : ℝ}
    (ht0 : 0 ≤ t 0) (hK : 0 ≤ K) (hu : ∀ j, 0 ≤ u j)
    (hu_step : ∀ j, u (j + 1) ≤ K * t j * u j)
    (ht_step : ∀ j, t (j + 1) ≤ (1 + K * u j) * t j)
    (hu0 : u 0 ≤ 2 * t 0) (hsmall : 4 * K * t 0 ≤ log 2)
    (hbudget : 4 * K * t 0 ≤ η) (hδ : ∀ j, 0 ≤ δ j ∧ δ j ≤ K * u j) :
    (∀ j, u j ≤ (1 / 2 : ℝ) ^ j * u 0 ∧
      t j ≤ t 0 * exp (K * ∑ i ∈ range j, u i) ∧ t j ≤ 2 * t 0 ∧
      (∑ i ∈ range j, u i) ≤ 2 * u 0 ∧
      (∑ i ∈ range j, δ i) ≤ 2 * K * u 0 ∧ δ j < 1 / 2) ∧
      Summable u ∧ (∑' j, u j) ≤ 2 * u 0 ∧
      Summable δ ∧ (∑' j, δ j) ≤ 2 * K * u 0 ∧ 2 * K * u 0 ≤ η := by
  have hlog : log 2 < 1 := by
    have hh := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num at hh ⊢
    exact hh
  have hku : 2 * K * u 0 ≤ log 2 := by nlinarith [mul_le_mul_of_nonneg_left hu0 hK]
  have hexp : exp (K * (u 0 / (1 - (1 / 2 : ℝ)))) ≤ 2 := by
    calc
      _ ≤ exp (log 2) := exp_le_exp.mpr (by norm_num; nlinarith)
      _ = 2 := exp_log (by norm_num)
  have hboot : K * (t 0 * exp (K * (u 0 / (1 - (1 / 2 : ℝ))))) ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hexp (mul_nonneg hK ht0)
    nlinarith
  obtain ⟨hb, hs, hts⟩ := coupled_recurrence_bounds ht0 hK
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hu hu_step ht_step hboot
  have htsu : (∑' j, u j) ≤ 2 * u 0 := by norm_num at hts ⊢; nlinarith
  have hsδ : Summable δ := (hs.mul_left K).of_nonneg_of_le
    (fun j => (hδ j).1) (fun j => (hδ j).2)
  have htsδ : (∑' j, δ j) ≤ 2 * K * u 0 := calc
    _ ≤ ∑' j, K * u j := hsδ.tsum_le_tsum (fun j => (hδ j).2) (hs.mul_left K)
    _ = K * ∑' j, u j := tsum_mul_left
    _ ≤ 2 * K * u 0 := by nlinarith [mul_le_mul_of_nonneg_left htsu hK]
  refine ⟨?_, hs, htsu, hsδ, htsδ, ?_⟩
  · intro j
    refine ⟨(hb j).1, (hb j).2.2.1, ?_, ?_, ?_, ?_⟩
    · exact (hb j).2.2.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hexp ht0])
    · have hh := (hb j).2.1
      norm_num at hh ⊢
      nlinarith
    · exact (hsδ.sum_le_tsum _ (fun i _ => (hδ i).1)).trans htsδ
    · have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have huj : u j ≤ u 0 := (hb j).1.trans (by nlinarith [hu 0])
      have hh := (hδ j).2.trans (mul_le_mul_of_nonneg_left huj hK)
      nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hu0 hK]

end Real
