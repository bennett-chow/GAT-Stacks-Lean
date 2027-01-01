/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Interval.Set.Infinite
/-! # Finite prefixes of one fixed sampler and their least forward selectors

These order-theoretic tools serve the time-wise convergence theorem (journal Theorem 7.7).
ONE sequence of times `T : ℕ → I` is fixed before every test set. Its first `N` values form
the finite set `samplePrefix T N`; the times of `I` lying at or below one of them form
`sampleHull T N`; and `leastSample T N` sends each such time to the least of the first `N`
samples at or after it. The selector is monotone, lies forward, and fixes the prefix.

The diagonal choice of prefix lengths `N n → ∞` (slow enough that a family of eventual
properties, one for each prefix length, holds along the diagonal) uses main's
`Filter.exists_diagonal_eventually` (`RicciFlow/Order/Filter/DiagonalEventually.lean`).
Finally, on an interval every time is either the supremum or has rational times of the interval
arbitrarily close to its right.
-/
open Set Filter

/-- On an interval, a time is either the supremum, or rational times of the
interval lie strictly after it and arbitrarily close. -/
theorem Set.OrdConnected.eq_sSup_or_exists_rat_btwn {I : Set ℝ} (hI : OrdConnected I)
    {t : ℝ} (ht : t ∈ I) {ε : ℝ} (hε : 0 < ε) :
    t = sSup I ∨ ∃ q : ℚ, (q : ℝ) ∈ I ∧ t < q ∧ (q : ℝ) < t + ε := by
  by_cases h : ∃ s ∈ I, t < s
  · obtain ⟨s, hs, hts⟩ := h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hts (show t < t + ε by linarith))
    refine Or.inr ⟨q, hI.out ht hs ⟨hq1.le, hq2.le.trans (min_le_left _ _)⟩, hq1,
      hq2.trans_le (min_le_right _ _)⟩
  · push Not at h
    exact Or.inl (IsGreatest.csSup_eq ⟨ht, h⟩).symm

namespace Bamler.MetricFlowPair
variable {I : Set ℝ}

/-- The first `N` values of a fixed sampler, as real times. -/
def samplePrefix (T : ℕ → I) (N : ℕ) : Set ℝ := (fun j => (T j : ℝ)) '' Iio N

/-- The times of `I` at or below one of the first `N` samples. -/
def sampleHull (T : ℕ → I) (N : ℕ) : Set ℝ := {t | t ∈ I ∧ ∃ j < N, t ≤ (T j : ℝ)}

/-- Membership in a sampler prefix. -/
theorem mem_samplePrefix {T : ℕ → I} {N : ℕ} {x : ℝ} :
    x ∈ samplePrefix T N ↔ ∃ j < N, (T j : ℝ) = x := by
  simp [samplePrefix]

/-- A sampler prefix is finite. -/
theorem samplePrefix_finite (T : ℕ → I) (N : ℕ) : (samplePrefix T N).Finite :=
  (Set.finite_lt_nat N).image _

/-- A sampler prefix consists of times of `I`. -/
theorem samplePrefix_subset (T : ℕ → I) (N : ℕ) : samplePrefix T N ⊆ I := by
  rintro _ ⟨j, -, rfl⟩
  exact (T j).2

/-- The hull of a sampler prefix consists of times of `I`. -/
theorem sampleHull_subset (T : ℕ → I) (N : ℕ) : sampleHull T N ⊆ I := fun _ ht => ht.1

/-- A sampler prefix lies in its hull. -/
theorem samplePrefix_subset_sampleHull (T : ℕ → I) (N : ℕ) :
    samplePrefix T N ⊆ sampleHull T N := by
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨(T j).2, j, hj, le_rfl⟩

/-- The hull of a sampler prefix is `I` cut by finitely many closed half-lines. -/
theorem sampleHull_eq (T : ℕ → I) (N : ℕ) :
    sampleHull T N = I ∩ ⋃ j ∈ Iio N, Iic (T j : ℝ) := by
  ext t
  simp [sampleHull]

/-- The candidates for the least sample at or after a hull time. -/
private theorem forward_nonempty (T : ℕ → I) (N : ℕ) (t : sampleHull T N) :
    {x | x ∈ samplePrefix T N ∧ (t : ℝ) ≤ x}.Nonempty := by
  obtain ⟨j, hj, htj⟩ := t.2.2
  exact ⟨T j, ⟨j, hj, rfl⟩, htj⟩

private theorem forward_finite (T : ℕ → I) (N : ℕ) (t : ℝ) :
    {x | x ∈ samplePrefix T N ∧ t ≤ x}.Finite :=
  (samplePrefix_finite T N).subset fun _ hx => hx.1

private theorem forward_mem (T : ℕ → I) (N : ℕ) (t : sampleHull T N) :
    sInf {x | x ∈ samplePrefix T N ∧ (t : ℝ) ≤ x} ∈
      {x | x ∈ samplePrefix T N ∧ (t : ℝ) ≤ x} :=
  Set.Nonempty.csInf_mem (forward_nonempty T N t) (forward_finite T N t)

/-- The least of the first `N` samples at or after a hull time. -/
noncomputable def leastSample (T : ℕ → I) (N : ℕ) (t : sampleHull T N) : samplePrefix T N :=
  ⟨sInf {x | x ∈ samplePrefix T N ∧ (t : ℝ) ≤ x}, (forward_mem T N t).1⟩

/-- The least forward sample lies at or after the time. -/
theorem le_leastSample (T : ℕ → I) (N : ℕ) (t : sampleHull T N) :
    (t : ℝ) ≤ leastSample T N t :=
  (forward_mem T N t).2

/-- The least forward sample is at most every sample at or after the time. -/
theorem leastSample_le (T : ℕ → I) (N : ℕ) (t : sampleHull T N) {x : ℝ}
    (hx : x ∈ samplePrefix T N) (htx : (t : ℝ) ≤ x) : (leastSample T N t : ℝ) ≤ x :=
  csInf_le (forward_finite T N t).bddBelow ⟨hx, htx⟩

/-- The least forward sample is monotone. -/
theorem leastSample_mono (T : ℕ → I) (N : ℕ) : Monotone (leastSample T N) := by
  intro s t hst
  change (leastSample T N s : ℝ) ≤ leastSample T N t
  exact leastSample_le T N s (leastSample T N t).2 ((show (s : ℝ) ≤ t from hst).trans
    (le_leastSample T N t))

/-- The least forward sample fixes every sample. -/
theorem leastSample_of_mem (T : ℕ → I) (N : ℕ) (t : sampleHull T N)
    (ht : (t : ℝ) ∈ samplePrefix T N) : (leastSample T N t : ℝ) = t :=
  le_antisymm (leastSample_le T N t ht le_rfl) (le_leastSample T N t)

/-- A sample at or after a time which is least among the first `N` such samples is the least
forward sample. -/
theorem leastSample_eq (T : ℕ → I) (N : ℕ) (t : sampleHull T N) {k : ℕ} (hk : k < N)
    (htk : (t : ℝ) ≤ T k) (hmin : ∀ j < N, (t : ℝ) ≤ T j → (T k : ℝ) ≤ T j) :
    (leastSample T N t : ℝ) = T k := by
  apply le_antisymm (leastSample_le T N t ⟨k, hk, rfl⟩ htk)
  obtain ⟨j, hj, hjt⟩ := mem_samplePrefix.mp (leastSample T N t).2
  rw [← hjt]
  exact hmin j hj (hjt ▸ le_leastSample T N t)

/-- A time which is not a sample lies strictly before its least forward sample. -/
theorem lt_leastSample (T : ℕ → I) (N : ℕ) (t : sampleHull T N)
    (ht : (t : ℝ) ∉ samplePrefix T N) : (t : ℝ) < leastSample T N t :=
  lt_of_le_of_ne (le_leastSample T N t) fun h => ht (h ▸ (leastSample T N t).2)

end Bamler.MetricFlowPair
