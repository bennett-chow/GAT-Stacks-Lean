/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.FiniteCutoffCover
import HarmonicMaps.Topology.Algebra.Support

/-!
# Nested smooth cutoffs on uniformly shrinking scales

The cutoffs are constructed from finite covers. A strict radius margin forces
the parent cutoff to equal one on a neighborhood of the child's closed support,
including support points outside the original sets.
-/
open Set Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nested cutoff covers retain their individual centers and weights, together
with the exact sum, uniform aggregate budgets, and neighborhood nesting. -/
theorem exists_nested_smooth_cutoff_covers :
    ∃ (N : ℕ) (M₁ M₂ : ℝ≥0), ∀ (A : ℕ → Set E), (∀ n, TotallyBounded (A n)) →
      (∀ n, A (n + 1) ⊆ A n) → ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
      (∀ n, r (n + 1) ≤ r n / 1000) →
      ∃ S : ℕ → E → ℝ, ∀ n,
        (ContDiff ℝ ∞ (S n) ∧ HasCompactSupport (S n) ∧
        (∀ x, S n x ∈ Icc (0 : ℝ) 1) ∧
        (tsupport (S n) ⊆ ⋃ a ∈ A n, closedBall a (4 * r n)) ∧
        (∀ x ∈ A n, S n =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (∀ x ∈ tsupport (S (n + 1)), S n =ᶠ[𝓝 x] (fun _ => 1)) ∧
        ∀ x, r n * ‖fderiv ℝ (S n) x‖ ≤ (M₁ : ℝ) ∧
          (r n) ^ 2 * ‖fderiv ℝ (fderiv ℝ (S n)) x‖ ≤ (M₂ : ℝ)) ∧
        ∃ (s : Finset E) (φ : E → E → ℝ),
          (∀ a ∈ s, a ∈ A n) ∧
          (∀ x ∈ A n, ∃ a ∈ s, dist x a ≤ r n / 5) ∧
          (∀ a ∈ s, ∀ b ∈ s, a ≠ b → r n / 5 < dist a b) ∧
          (∀ x, (s.filter (fun a => dist a x ≤ 4 * r n)).card ≤ N) ∧
          (∀ a ∈ s, ContDiff ℝ ∞ (φ a) ∧ tsupport (φ a) ⊆ closedBall a (4 * r n) ∧
            ∀ x, 0 ≤ φ a x) ∧
          (∀ x, (∑ a ∈ s, φ a x) ≤ 1) ∧
          (∀ x, (∃ a ∈ s, dist x a < 3 * r n) → (∑ a ∈ s, φ a x) = 1) ∧
          (∀ x, r n * (∑ a ∈ s, ‖fderiv ℝ (φ a) x‖) ≤ (M₁ : ℝ) ∧
            (r n) ^ 2 * (∑ a ∈ s, ‖fderiv ℝ (fderiv ℝ (φ a)) x‖) ≤ (M₂ : ℝ)) ∧
          S n = fun x => ∑ a ∈ s, φ a x := by
  classical
  obtain ⟨N, M₁, M₂, h⟩ := exists_finite_smooth_cutoff_cover (E := E)
  refine ⟨N, M₁, M₂, ?_⟩
  intro A hA hmono r hr hshrink
  have hall (n : ℕ) := h (A n) (hA n) (r n) (hr n)
  choose s φ hs hc hsep hover hφ hsum hfull hder using hall
  let S : ℕ → E → ℝ := fun n x => ∑ a ∈ s n, φ n a x
  have hsupport (n : ℕ) : tsupport (S n) ⊆ ⋃ a ∈ s n, tsupport (φ n a) :=
    Finset.tsupport_sum_subset (s n) (φ n)
  have hone (n : ℕ) {x : E} (hx : ∃ a ∈ s n, dist x a < 3 * r n) :
      S n =ᶠ[𝓝 x] (fun _ => 1) := by
    obtain ⟨a, ha, hxa⟩ := hx
    filter_upwards [isOpen_ball.mem_nhds hxa] with y hy
    exact hfull n y ⟨a, ha, hy⟩
  refine ⟨S, ?_⟩
  intro n
  refine ⟨?_, s n, φ n, hs n, hc n, hsep n, hover n, hφ n, hsum n,
    hfull n, hder n, rfl⟩
  have hsmooth : ContDiff ℝ ∞ (S n) := ContDiff.sum fun a ha => (hφ n a ha).1
  have hball : tsupport (S n) ⊆ ⋃ a ∈ s n, closedBall a (4 * r n) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hsupport n hx)
    obtain ⟨ha, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, (hφ n a ha).2.1 hxa⟩⟩
  refine ⟨hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.isCompact_biUnion (s n) (fun a _ => isCompact_closedBall a _)).of_isClosed_subset
      (isClosed_tsupport _) hball
  · intro x
    exact ⟨Finset.sum_nonneg (fun a ha => (hφ n a ha).2.2 x), hsum n x⟩
  · intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hball hx)
    obtain ⟨ha, hxa⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨hs n a ha, hxa⟩⟩
  · intro x hx
    obtain ⟨a, ha, hdist⟩ := hc n x hx
    exact hone n ⟨a, ha, by linarith [hr n]⟩
  · intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp (hsupport (n + 1) hx)
    obtain ⟨hb, hxb⟩ := mem_iUnion.mp hb
    have hdist : dist x b ≤ 4 * r (n + 1) := (hφ (n + 1) b hb).2.1 hxb
    obtain ⟨a, ha, hba⟩ := hc n b (hmono n (hs (n + 1) b hb))
    apply hone n ⟨a, ha, ?_⟩
    have ht := dist_triangle x b a
    linarith [hshrink n, hr n]
  · intro x
    constructor
    · apply le_trans _ (hder n x).1
      apply mul_le_mul_of_nonneg_left _ (hr n).le
      change ‖fderiv ℝ (fun y => ∑ a ∈ s n, φ n a y) x‖ ≤ _
      rw [fderiv_fun_sum (fun a ha => ((hφ n a ha).1.differentiable (by simp)) x)]
      exact norm_sum_le (s n) (fun a => fderiv ℝ (φ n a) x)
    · apply le_trans _ (hder n x).2
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg (r n))
      exact norm_fderiv_fderiv_sum_le (s n) (φ n)
        (fun a ha => (hφ n a ha).1.of_le (by norm_num)) x

/-- Nested totally bounded sets admit compactly supported smooth cutoffs with
uniform first/second scaled derivative bounds and neighborhood nesting. -/
theorem exists_nested_smooth_cutoffs :
    ∃ M₁ M₂ : ℝ≥0, ∀ (A : ℕ → Set E), (∀ n, TotallyBounded (A n)) →
      (∀ n, A (n + 1) ⊆ A n) → ∀ r : ℕ → ℝ, (∀ n, 0 < r n) →
      (∀ n, r (n + 1) ≤ r n / 1000) →
      ∃ S : ℕ → E → ℝ, ∀ n,
        ContDiff ℝ ∞ (S n) ∧ HasCompactSupport (S n) ∧
        (∀ x, S n x ∈ Icc (0 : ℝ) 1) ∧
        (tsupport (S n) ⊆ ⋃ a ∈ A n, closedBall a (4 * r n)) ∧
        (∀ x ∈ A n, S n =ᶠ[𝓝 x] (fun _ => 1)) ∧
        (∀ x ∈ tsupport (S (n + 1)), S n =ᶠ[𝓝 x] (fun _ => 1)) ∧
        ∀ x, r n * ‖fderiv ℝ (S n) x‖ ≤ (M₁ : ℝ) ∧
          (r n) ^ 2 * ‖fderiv ℝ (fderiv ℝ (S n)) x‖ ≤ (M₂ : ℝ) := by
  obtain ⟨_N, M₁, M₂, h⟩ := exists_nested_smooth_cutoff_covers (E := E)
  refine ⟨M₁, M₂, ?_⟩
  intro A hA hmono r hr hshrink
  obtain ⟨S, hS⟩ := h A hA hmono r hr hshrink
  exact ⟨S, fun n => (hS n).1⟩
