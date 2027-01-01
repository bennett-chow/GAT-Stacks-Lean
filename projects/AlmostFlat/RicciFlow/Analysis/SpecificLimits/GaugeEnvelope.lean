/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.SpecificLimits.CoupledRecurrence

/-! # Construction of scalar envelopes before geometric iteration

The sequences are constructed by the coupled equality recurrence. Their
bounds, summability, and cumulative gauge budget therefore hold before any
geometric correction is chosen. The total-torsion envelope is nondecreasing,
which also supplies the needed fluctuation-to-total ratio at every stage.
-/

open Finset
namespace Real

/-- Construct the scalar envelopes used to build successive geometric gauges.
No recurrence or convergence hypothesis on a future sequence is assumed.
The product controlling the actual pre-projection residual is summable too. -/
theorem exists_gauge_recurrence_envelope {K t₀ u₀ η : ℝ}
    (hK : 0 ≤ K) (ht₀ : 0 ≤ t₀) (hu₀ : 0 ≤ u₀)
    (hut : u₀ ≤ 2 * t₀) (hsmall : 4 * K * t₀ ≤ log 2)
    (hbudget : 4 * K * t₀ ≤ η) :
    ∃ t u : ℕ → ℝ,
      t 0 = t₀ ∧ u 0 = u₀ ∧
      (∀ n, t (n + 1) = (1 + K * u n) * t n ∧
        u (n + 1) = K * t n * u n) ∧
      (∀ n, 0 ≤ t n ∧ 0 ≤ u n ∧ t₀ ≤ t n ∧ t n ≤ 2 * t₀ ∧
        u n ≤ (1 / 2 : ℝ) ^ n * u₀ ∧ u n ≤ 2 * t n ∧
        K * u n < 1 / 2 ∧ (∑ i ∈ range n, K * u i) ≤ η) ∧
      Summable u ∧ (∑' n, u n) ≤ 2 * u₀ ∧
      Summable (fun n => K * u n) ∧ (∑' n, K * u n) ≤ η ∧
      Summable (fun n => t n * u n) := by
  let a : ℕ → ℝ × ℝ := Nat.rec (t₀, u₀)
    (fun _ p => ((1 + K * p.2) * p.1, K * p.1 * p.2))
  let t := fun n => (a n).1
  let u := fun n => (a n).2
  have htzero : t 0 = t₀ := rfl
  have huzero : u 0 = u₀ := rfl
  have hstep (n : ℕ) : t (n + 1) = (1 + K * u n) * t n ∧
      u (n + 1) = K * t n * u n := ⟨rfl, rfl⟩
  have hnon (n : ℕ) : 0 ≤ t n ∧ 0 ≤ u n := by
    induction n with
    | zero => exact ⟨ht₀, hu₀⟩
    | succ n ih =>
      rw [(hstep n).1, (hstep n).2]
      exact ⟨mul_nonneg (add_nonneg zero_le_one (mul_nonneg hK ih.2)) ih.1,
        mul_nonneg (mul_nonneg hK ih.1) ih.2⟩
  have hlow (n : ℕ) : t₀ ≤ t n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [(hstep n).1]
      have hh := mul_nonneg (mul_nonneg hK (hnon n).2) (hnon n).1
      nlinarith
  obtain ⟨hb, hsu, htsu, hsδ, htsδ, hbudget'⟩ :=
    gauge_recurrence_bounds (t := t) (u := u) (δ := fun n => K * u n)
      ht₀ hK (fun n => (hnon n).2)
      (fun n => (hstep n).2.le) (fun n => (hstep n).1.le)
      hut hsmall hbudget (fun n => ⟨mul_nonneg hK (hnon n).2, le_rfl⟩)
  refine ⟨t, u, htzero, huzero, hstep, ?_, hsu, htsu, hsδ,
    htsδ.trans hbudget', ?_⟩
  · intro n
    have hup : u n ≤ u₀ := (hb n).1.trans (by
      change (1 / 2 : ℝ) ^ n * u₀ ≤ u₀
      exact mul_le_of_le_one_left hu₀ (pow_le_one₀ (by norm_num) (by norm_num)))
    exact ⟨(hnon n).1, (hnon n).2, hlow n, (hb n).2.2.1, (hb n).1,
      hup.trans (hut.trans (mul_le_mul_of_nonneg_left (hlow n) (by norm_num))),
      (hb n).2.2.2.2.2, (hb n).2.2.2.2.1 |>.trans hbudget'⟩
  · apply (hsu.mul_left (2 * t₀)).of_nonneg_of_le
    · exact fun n => mul_nonneg (hnon n).1 (hnon n).2
    · exact fun n => mul_le_mul_of_nonneg_right (hb n).2.2.1 (hnon n).2

end Real
