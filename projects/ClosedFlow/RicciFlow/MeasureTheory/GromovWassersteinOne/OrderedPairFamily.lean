/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import Mathlib.Tactic.Choose
/-! # Orienting a family of ordered pairwise ambients
The new family is chosen before all probability sequences, and preserves
exact costs despite the dependent source types and their metric structures.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Metric.CommonEmbedding
/-- Ambients indexed in decreasing index order can be reoriented to the
original ordered pair, with the exact cost identity for every probability family. -/
theorem exists_pairwise_family_of_ordered
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    (e : ∀ p : ℕ × ℕ, CommonEmbedding (X (max p.1 p.2)) (X (min p.1 p.2))) :
    ∃ f : ∀ m n, CommonEmbedding (X m) (X n),
      ∀ μ : ∀ n, ProbabilityMeasure (X n), ∀ p : ℕ × ℕ,
        (f p.1 p.2).cost (μ p.1) (μ p.2) =
          (e p).cost (μ (max p.1 p.2)) (μ (min p.1 p.2)) := by
  have hex : ∀ m n, ∃ b : CommonEmbedding (X m) (X n),
      ∀ μ : ∀ j, ProbabilityMeasure (X j),
        b.cost (μ m) (μ n) = (e (m, n)).cost (μ (max m n)) (μ (min m n)) := by
    intro m n
    rcases le_total m n with h | h
    · have hb : ∃ b : CommonEmbedding (X (min m n)) (X (max m n)),
          ∀ μ : ∀ j, ProbabilityMeasure (X j),
            b.cost (μ (min m n)) (μ (max m n)) =
              (e (m, n)).cost (μ (max m n)) (μ (min m n)) :=
        ⟨(e (m, n)).swap, fun μ => (e (m, n)).cost_swap _ _⟩
      exact (congrArg₂ (fun l r : ℕ => ∃ b : CommonEmbedding (X l) (X r),
        ∀ μ : ∀ j, ProbabilityMeasure (X j),
          b.cost (μ l) (μ r) = (e (m, n)).cost (μ (max m n)) (μ (min m n)))
          (min_eq_left h) (max_eq_right h)).mp hb
    · have hb : ∃ b : CommonEmbedding (X (max m n)) (X (min m n)),
          ∀ μ : ∀ j, ProbabilityMeasure (X j),
            b.cost (μ (max m n)) (μ (min m n)) =
              (e (m, n)).cost (μ (max m n)) (μ (min m n)) :=
        ⟨e (m, n), fun _ => rfl⟩
      exact (congrArg₂ (fun l r : ℕ => ∃ b : CommonEmbedding (X l) (X r),
        ∀ μ : ∀ j, ProbabilityMeasure (X j),
          b.cost (μ l) (μ r) = (e (m, n)).cost (μ (max m n)) (μ (min m n)))
          (max_eq_left h) (min_eq_right h)).mp hb
  choose f hf using hex
  exact ⟨f, fun μ p => hf p.1 p.2 μ⟩
end Metric.CommonEmbedding
