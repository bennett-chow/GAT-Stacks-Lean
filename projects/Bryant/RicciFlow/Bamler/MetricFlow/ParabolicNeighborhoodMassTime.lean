/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodKernelTail
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSlice

/-! # Comparison of actual P-star masses at different times -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow
universe u

/-- Backward reproduction and the actual kernel tail compare whole slices
under ONE conjugate heat flow. No tail bound is supplied by the caller. -/
theorem ConjugateHeatFlow.parabolicNeighborhood_slice_le_add_tail
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (x : SpaceTime F) (A₀ A₁ Tm₀ Tm₁ Tp₀ Tp₁ : ℝ≥0)
    (hA : A₀ < A₁) (hTm : Tm₀ ≤ Tm₁)
    (hb₀ : (x.time : ℝ) - Tm₀ ∈ I) (hb₁ : (x.time : ℝ) - Tm₁ ∈ I)
    (s t : I) (hs : (x.time : ℝ) - Tm₀ ≤ s) (hst : s ≤ t)
    (ht : (t : ℝ) ≤ (x.time : ℝ) + Tp₁) :
    (μ.probability s : Measure _)
      {z | (⟨s, z⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀} ≤
      (μ.probability t : Measure _)
        {y | (⟨t, y⟩ : SpaceTime F) ∈ parabolicNeighborhood F x A₁ Tm₁ Tp₁ hb₁} +
        ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) /
          ((A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞)) := by
  let S := {z : F.Slice s | (⟨s, z⟩ : SpaceTime F) ∈
    parabolicNeighborhood F x A₀ Tm₀ Tp₀ hb₀}
  let B := {y : F.Slice t | (⟨t, y⟩ : SpaceTime F) ∈
    parabolicNeighborhood F x A₁ Tm₁ Tp₁ hb₁}
  let c := ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) /
    ((A₁ : ℝ≥0∞) - (A₀ : ℝ≥0∞))
  have hS : MeasurableSet S :=
    (F.isOpen_parabolicNeighborhood_slice x A₀ Tm₀ Tp₀ hb₀ s).measurableSet
  have hB : MeasurableSet B :=
    (F.isOpen_parabolicNeighborhood_slice x A₁ Tm₁ Tp₁ hb₁ t).measurableSet
  change (μ.probability s : Measure _) S ≤ (μ.probability t : Measure _) B + c
  rw [μ.reproduction s t hst, Measure.bind_apply hS (F.kernel s t hst).aemeasurable,
    ← lintegral_add_compl (fun y => F.kernel s t hst y S) hB]
  have hi : (∫⁻ y in B, F.kernel s t hst y S ∂(μ.probability t : Measure _)) ≤
      (μ.probability t : Measure _) B := by
    calc
      _ ≤ ∫⁻ _ in B, (1 : ℝ≥0∞) ∂(μ.probability t : Measure _) :=
        lintegral_mono (fun _ => prob_le_one)
      _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
  have ho : (∫⁻ y in Bᶜ, F.kernel s t hst y S ∂(μ.probability t : Measure _)) ≤ c := by
    calc
      _ ≤ ∫⁻ _ in Bᶜ, c ∂(μ.probability t : Measure _) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB.compl] with y hy
        exact F.kernel_parabolicNeighborhood_slice_le_of_not_mem hH x A₀ A₁ Tm₀ Tm₁
          Tp₀ Tp₁ hA hTm hb₀ hb₁ s t hs hst ht y hy
      _ = c * (μ.probability t : Measure _) Bᶜ := by
        simp only [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ c * 1 := mul_le_mul' le_rfl prob_le_one
      _ = c := mul_one c
  exact add_le_add hi ho

end Bamler.MetricFlow
