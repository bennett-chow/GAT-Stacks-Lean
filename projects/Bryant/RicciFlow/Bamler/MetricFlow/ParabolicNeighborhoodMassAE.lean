/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodMassExtension
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IsLUB

/-! # Whole-slice mass bounds from almost every future time -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
universe u

/-- Bounds at almost every time of an admitted future interval control the
earlier whole slice of the same conjugate heat flow. The upper time face is
explicit, so no later slice outside the enlarged neighborhood is used. -/
theorem ConjugateHeatFlow.parabolicNeighborhood_slice_le_of_ae_future_bounds
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (x : SpaceTime F)
    (A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ : ℝ≥0) (hA : A₀ < A₁) (hTm : Tm₀ ≤ Tm₁)
    (hb₀ : (x.time : ℝ) - Tm₀ ∈ I) (hb₁ : (x.time : ℝ) - Tm₁ ∈ I)
    (s : I) (hs : (x.time : ℝ) - Tm₀ ≤ s) {b : ℝ} (hsb : (s : ℝ) < b)
    (hband : Ioo (s : ℝ) b ⊆ I) (hupper : b ≤ (x.time : ℝ) + Tp₁) {C : ℝ≥0∞}
    (hbound : ∀ᵐ t ∂volume, ∀ ht : t ∈ Ioo (s : ℝ) b,
      (μ.probability ⟨t, hband ht⟩ : Measure _) {y |
        (⟨⟨t, hband ht⟩, y⟩ : SpaceTime F) ∈
          parabolicNeighborhood F x A₁ Tm₁ Tp₁ hb₁} ≤ C) :
    (μ.probability s : Measure _) {z |
      (⟨s, z⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀} ≤ C := by
  obtain ⟨t, -, hmem, ht⟩ :=
    (Measure.dense_of_ae hbound).exists_seq_strictAnti_tendsto_of_lt hsb
  let times : ℕ → I := fun k => ⟨t k, hband (hmem k).1⟩
  refine μ.parabolicNeighborhood_slice_le_of_future_bounds F hH x
    A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ hA hTm hb₀ hb₁ s hs times ht ?_
  exact Eventually.of_forall fun k =>
    ⟨(hmem k).1.1.le, (hmem k).1.2.le.trans hupper, (hmem k).2 (hmem k).1⟩

end Bamler.MetricFlow
