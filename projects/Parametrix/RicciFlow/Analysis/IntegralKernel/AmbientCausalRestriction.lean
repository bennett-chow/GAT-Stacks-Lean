/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientCausality

/-! # Actual causal restriction of the original fixed-domain convolution -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped NNReal
namespace MeasureTheory


/-- Causal factors restrict the actual fixed-domain integral to precisely
the intersection of the original slab and the strict endpoint interval. -/
theorem integral_spacetime_causal_product_restrict
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b : ℝ) (ρ : ℝ × M → ℝ≥0) (t s : ℝ) (f g : ℝ × M → ℝ)
    (hf : ∀ z, z.1 ∈ Icc a b → t ≤ z.1 → f z = 0)
    (hg : ∀ z, z.1 ∈ Icc a b → z.1 ≤ s → g z = 0) :
    (∫ z, f z * g z ∂spacetimeMeasure μ a b ρ) =
      ∫ z in (Icc a b ∩ Ioo s t) ×ˢ univ, f z * g z ∂spacetimeMeasure μ a b ρ := by
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [spacetimeMeasure_ae_time_mem μ a b ρ] with z hz hnot
  have hn : ¬ (s < z.1 ∧ z.1 < t) := fun h => hnot ⟨⟨hz, h⟩, mem_univ _⟩
  by_cases hs : s < z.1
  · have ht : t ≤ z.1 := le_of_not_gt (fun h => hn ⟨hs, h⟩)
    rw [hf z hz ht, zero_mul]
  · rw [hg z hz (le_of_not_gt hs), mul_zero]

/-- The actual finite Volterra recursion has exactly its causal time domain. -/
theorem ambient_leftKernelIterate_succ_restrict
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b : ℝ) (hab : a ≤ b) (ρ : ℝ × M → ℝ≥0)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (n : ℕ) (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) :
    leftKernelIterate (spacetimeMeasure μ a b ρ) R (n + 1) x y =
      ∫ z in (Icc a b ∩ Ioo y.1 x.1) ×ˢ univ,
        R x z * leftKernelIterate (spacetimeMeasure μ a b ρ) R n z y
          ∂spacetimeMeasure μ a b ρ := by
  apply integral_spacetime_causal_product_restrict
  · intro z hzJ hxz
    exact hz x ⟨hx, mem_univ _⟩ z ⟨hJ hzJ, mem_univ _⟩ hxz
  · intro z hzJ hzy
    exact ambient_leftKernelIterate_causal μ a b hab ρ hO hOI hJ R hz n z y (hJ hzJ) hy hzy

/-- The genuine infinite correction convolution has the same causal time domain. -/
theorem ambient_leftKernelResolvent_convolution_restrict
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b : ℝ) (hab : a ≤ b) (ρ : ℝ × M → ℝ≥0)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) :
    (∫ z, R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y
      ∂spacetimeMeasure μ a b ρ) =
      ∫ z in (Icc a b ∩ Ioo y.1 x.1) ×ˢ univ,
        R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y
          ∂spacetimeMeasure μ a b ρ := by
  apply integral_spacetime_causal_product_restrict
  · intro z hzJ hxz
    exact hz x ⟨hx, mem_univ _⟩ z ⟨hJ hzJ, mem_univ _⟩ hxz
  · intro z hzJ hzy
    exact ambient_leftKernelResolvent_causal μ a b hab ρ hO hOI hJ R hz z y (hJ hzJ) hy hzy

end MeasureTheory
