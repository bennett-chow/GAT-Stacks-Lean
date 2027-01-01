/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.SecondMoments

/-! # Uniform moments for families with varying underlying manifolds

Compactness handles each of finitely many initial manifolds independently.
Their centers need not lie in the source of a convergence embedding.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open RicciFlow.Analysis.Heat.Evolving
open scoped ContDiff Topology BigOperators
namespace DifferentialGeometry
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- One second-moment bound for a finite prefix, even when every manifold differs. -/
theorem exists_uniform_secondMoment_bound_prefix
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (M i)} {a b : ℝ} (N : ℕ)
    (hg : ∀ i < N, MetricFamilyLocallySmoothOn (g i) a b) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i < N, ∀ t ∈ Icc a b, ∀ z : M i,
      ∀ μ : ProbabilityMeasure (M i),
        (∫ y, (riemannianEDistOf (g i t) z y).toReal ^ 2 ∂(μ : Measure (M i))) ≤ C := by
  classical
  choose C hC hb using fun i : Fin N =>
    exists_uniform_secondMoment_bound (hg i i.isLt) hab
  refine ⟨∑ i : Fin N, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro i hi t ht z μ
  exact (hb ⟨i, hi⟩ t ht z μ).trans
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ (⟨i, hi⟩ : Fin N)))

/-- An eventual bound for actual moments extends to all indices in a sequence
of closed metric families. The prescribed probabilities and sets of centers
may vary freely with the index. -/
theorem exists_uniform_secondMoment_bound_of_eventually
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (M i)} {a b : ℝ}
    (hg : ∀ i, MetricFamilyLocallySmoothOn (g i) a b) (hab : a ≤ b)
    (Z : ∀ i, Set (M i)) (μ : ∀ i, ℝ → ProbabilityMeasure (M i))
    (htail : ∃ B : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ∀ z ∈ Z i,
      (∫ y, (riemannianEDistOf (g i t) z y).toReal ^ 2 ∂(μ i t : Measure (M i))) ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ Icc a b, ∀ z ∈ Z i,
      (∫ y, (riemannianEDistOf (g i t) z y).toReal ^ 2 ∂(μ i t : Measure (M i))) ≤ C := by
  obtain ⟨B, hB⟩ := htail
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB
  obtain ⟨A, hA, ha⟩ := exists_uniform_secondMoment_bound_prefix N (fun i _ => hg i) hab
  refine ⟨max A B, hA.trans (le_max_left _ _), fun i t ht z hz => ?_⟩
  by_cases hi : i < N
  · exact (ha i hi t ht z (μ i t)).trans (le_max_left _ _)
  · exact (hN i (Nat.le_of_not_lt hi) t ht z hz).trans (le_max_right _ _)

end DifferentialGeometry
