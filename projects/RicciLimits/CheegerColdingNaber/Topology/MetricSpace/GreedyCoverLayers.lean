/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.FiniteSeparatedNet

/-! Actual greedy layers for a quantitative separated-cover construction. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Construct finite separated nets in successive actual residual sets,
removing enlarged balls after each stage. Later centers avoid every earlier
enlarged ball. This is a producer for multiscale packing, not an assumed cover. -/
theorem TotallyBounded.exists_greedy_cover_layers
    {X : Type*} [PseudoMetricSpace X] {A : Set X} (hA : TotallyBounded A)
    (r : ℕ → ℝ≥0) (hr : ∀ n, 0 < r n) (α : ℝ) :
    ∃ T P : ℕ → Set X, T 0 = A ∧
      (∀ n, T n ⊆ A ∧ P n ⊆ T n ∧ (P n).Finite ∧
        IsSeparated (3 * r n) (P n) ∧ IsCover (3 * r n) (T n) (P n) ∧
        T (n + 1) = T n \ ⋃ z ∈ P n, ball z (α * (r n : ℝ))) ∧
      ∀ l k, l < k → ∀ z ∈ P l, ∀ w ∈ P k, α * (r l : ℝ) ≤ dist w z := by
  classical
  have hex (B : {B : Set X // B ⊆ A}) (n : ℕ) :=
    (hA.subset B.property).exists_finite_separated_cover
      (show 0 < 3 * r n from mul_pos (by norm_num) (hr n))
  let net (B : {B : Set X // B ⊆ A}) (n : ℕ) : Set X := (hex B n).choose
  have hnet (B : {B : Set X // B ⊆ A}) (n : ℕ) :
      net B n ⊆ B ∧ (net B n).Finite ∧ IsSeparated (3 * r n) (net B n) ∧
        IsCover (3 * r n) (B : Set X) (net B n) := (hex B n).choose_spec
  let step (n : ℕ) (B : {B : Set X // B ⊆ A}) : {B : Set X // B ⊆ A} :=
    ⟨(B : Set X) \ ⋃ z ∈ net B n, ball z (α * (r n : ℝ)),
      sdiff_subset.trans B.property⟩
  let seq : ℕ → {B : Set X // B ⊆ A} := Nat.rec ⟨A, subset_rfl⟩ step
  let T (n : ℕ) : Set X := (seq n).val
  let P (n : ℕ) := net (seq n) n
  have hrec (n : ℕ) : T (n + 1) = T n \ ⋃ z ∈ P n, ball z (α * (r n : ℝ)) := rfl
  have hanti : Antitone T := antitone_nat_of_succ_le fun n => by
    rw [hrec]
    exact sdiff_subset
  refine ⟨T, P, rfl, ?_, ?_⟩
  · intro n
    exact ⟨(seq n).property, (hnet (seq n) n).1, (hnet (seq n) n).2.1,
      (hnet (seq n) n).2.2.1, (hnet (seq n) n).2.2.2, hrec n⟩
  · intro l k hlk z hz w hw
    have hwt : w ∈ T (l + 1) := hanti (Nat.succ_le_of_lt hlk) ((hnet (seq k) k).1 hw)
    rw [hrec l] at hwt
    by_contra hlt
    exact hwt.2 (mem_iUnion₂.mpr ⟨z, hz, (not_le.mp hlt)⟩)
