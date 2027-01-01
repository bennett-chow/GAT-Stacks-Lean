/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientEndpointJets

/-! # Common causal derivative bounds from the original ambient finite regularity -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace MeasureTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The actual ambient kernel is continuous on every retained compact time
carrier inside its original coefficient interval. -/
theorem ambient_kernel_continuous_on_carrier
    {O : Set ℝ} {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    {A B : ℝ} (hAB : Icc A B ⊆ O) :
    Continuous (fun w : (Icc A B × M) × (Icc A B × M) =>
      R (timeSlabEmbedding A B w.1) (timeSlabEmbedding A B w.2)) := by
  have hι : Continuous (timeSlabEmbedding (M := M) A B) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact hR.continuousOn.comp_continuous
    ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd))
    (fun w => ⟨⟨hAB w.1.1.property, mem_univ _⟩, hAB w.2.1.property, mem_univ _⟩)

variable [CompactSpace M]

/-- The original ambient Cq and causal hypotheses supply one common causal
bound for the kernel and all actual endpoint derivatives through order q on
two compact coordinate neighborhoods. No jet field or bound is postulated. -/
theorem ambient_causal_kernel_common_jet_bound
    {O : Set ℝ} (hO : IsOpen O) {R : (ℝ × M) → (ℝ × M) → ℝ} {m : ℕ}
    (hR : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) m
      (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    {A B : ℝ} (hAB : Icc A B ⊆ O) (c d : M)
    {K L : Set (ℝ × E)} (hK : IsCompact K) (hL : IsCompact L)
    (hKU : K ⊆ O ×ˢ (extChartAt I c).target)
    (hLU : L ⊆ O ×ˢ (extChartAt I d).target) :
    ∃ C ≥ 0,
      (∀ x y : Icc A B × M,
        ‖R (timeSlabEmbedding A B x) (timeSlabEmbedding A B y)‖ ≤
          C * (if y.1.val < x.1.val then 1 else 0)) ∧
      (∀ k ≤ m, ∀ u ∈ K, ∀ z : Icc A B × M,
        ‖iteratedFDeriv ℝ k
          (fun v => R (spacetimeChartPoint (I := I) c v) (timeSlabEmbedding A B z)) u‖ ≤
            C * (if z.1.val < u.1 then 1 else 0)) ∧
      (∀ k ≤ m, ∀ u ∈ L, ∀ z : Icc A B × M,
        ‖iteratedFDeriv ℝ k
          (fun v => R (timeSlabEmbedding A B z) (spacetimeChartPoint (I := I) d v)) u‖ ≤
            C * (if u.1 < z.1.val then 1 else 0)) := by
  have hc := ambient_kernel_continuous_on_carrier hR hAB
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨hleft, hjl⟩ := ambient_kernel_later_coordinate_jets hO hR c hAB
  obtain ⟨hright, hjr⟩ := ambient_kernel_earlier_coordinate_jets hO hR d hAB
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_causal_later_endpoint_jet_bound
    (hO.prod (isOpen_extChartAt_target c)) hK hKU
    (fun z : Icc A B × M => z.1.val) hleft hjl (by
      intro u hu z ht
      exact hz _ ⟨hu.1, mem_univ _⟩ _ ⟨hAB z.1.property, mem_univ _⟩ ht)
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_causal_earlier_endpoint_jet_bound
    (hO.prod (isOpen_extChartAt_target d)) hL hLU
    (fun z : Icc A B × M => z.1.val) hright hjr (by
      intro u hu z ht
      exact hz _ ⟨hAB z.1.property, mem_univ _⟩ _ ⟨hu.1, mem_univ _⟩ ht)
  let C := max C₀ 0 + C₁ + C₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h₀ : C₀ ≤ C := by dsimp only [C]; linarith [le_max_left C₀ 0]
  have h₁ : C₁ ≤ C := by dsimp only [C]; linarith [le_max_right C₀ 0]
  have h₂ : C₂ ≤ C := by dsimp only [C]; linarith [le_max_right C₀ 0]
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro x y
    split_ifs with ht
    · simpa only [mul_one] using (hC₀ (x, y) (mem_univ _)).trans h₀
    · rw [hz _ ⟨hAB x.1.property, mem_univ _⟩ _ ⟨hAB y.1.property, mem_univ _⟩
        (le_of_not_gt ht), norm_zero, mul_zero]
  · intro k hk u hu z
    exact (hb₁ k hk u hu z).trans (mul_le_mul_of_nonneg_right h₁ (by split_ifs <;> norm_num))
  · intro k hk u hu z
    exact (hb₂ k hk u hu z).trans (mul_le_mul_of_nonneg_right h₂ (by split_ifs <;> norm_num))

end MeasureTheory
