/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Center control from intersecting P-star neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ}

/-- Two intersecting P-star neighborhoods put the first center in an enlarged
neighborhood of the second. Only the sum of the spatial radii is needed. -/
theorem mem_parabolicNeighborhood_of_overlap_of_le (F : MetricFlow.{u} I)
    (x₁ x₂ : F.SpaceTime) (A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ A Tm Tp : ℝ≥0)
    (hA : A₁ + A₂ ≤ A) (hm : Tm₁ + Tp₁ + Tm₂ ≤ Tm) (hp : Tm₁ + Tp₂ ≤ Tp)
    (hb₁ : (x₁.time : ℝ) - Tm₁ ∈ I) (hb₂ : (x₂.time : ℝ) - Tm₂ ∈ I)
    (hb : (x₂.time : ℝ) - Tm ∈ I)
    (hinter : (F.parabolicNeighborhood x₁ A₁ Tm₁ Tp₁ hb₁ ∩
      F.parabolicNeighborhood x₂ A₂ Tm₂ Tp₂ hb₂).Nonempty) :
    x₁ ∈ F.parabolicNeighborhood x₂ A Tm Tp hb := by
  obtain ⟨z, ⟨hzl₁, hzu₁, hzc₁⟩, ⟨hzl₂, hzu₂, hzc₂⟩⟩ := hinter
  have hm' : (Tm₁ : ℝ) + Tp₁ + Tm₂ ≤ Tm := by exact_mod_cast hm
  have hp' : (Tm₁ : ℝ) + Tp₂ ≤ Tp := by exact_mod_cast hp
  let b₁ : I := ⟨(x₁.time : ℝ) - Tm₁, hb₁⟩
  let b₂ : I := ⟨(x₂.time : ℝ) - Tm₂, hb₂⟩
  let b : I := ⟨(x₂.time : ℝ) - Tm, hb⟩
  have hbb₁ : b ≤ b₁ := by
    change (x₂.time : ℝ) - Tm ≤ (x₁.time : ℝ) - Tm₁
    change (x₂.time : ℝ) - Tm₂ ≤ z.time at hzl₂
    linarith only [hm', hzl₂, hzu₁]
  have hbb₂ : b ≤ b₂ := by
    change (x₂.time : ℝ) - Tm ≤ (x₂.time : ℝ) - Tm₂
    linarith only [hm', Tm₁.coe_nonneg, Tp₁.coe_nonneg]
  have hb₁x : b₁ ≤ x₁.time := sub_le_self _ Tm₁.coe_nonneg
  have hb₂x : b₂ ≤ x₂.time := sub_le_self _ Tm₂.coe_nonneg
  refine ⟨hbb₁.trans hb₁x, ?_, ?_⟩
  · change (x₁.time : ℝ) - Tm₁ ≤ z.time at hzl₁
    linarith only [hp', hzl₁, hzu₂]
  · have h2z := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₂ x₂.time z.time hbb₂ hb₂x hzl₂ x₂.point z.point).trans_lt hzc₂
    have h1z := (F.wassersteinOnePrimal_kernel_mono_of_terminal_times
      b b₁ x₁.time z.time hbb₁ hb₁x hzl₁ x₁.point z.point).trans_lt hzc₁
    rw [wassersteinOnePrimal_comm] at h1z
    calc
      _ ≤ _ := wassersteinOnePrimal_triangle _ _ _
      _ < (A₂ : ℝ≥0∞) + A₁ := ENNReal.add_lt_add h2z h1z
      _ = ((A₁ + A₂ : ℝ≥0) : ℝ≥0∞) := by simp [add_comm]
      _ ≤ (A : ℝ≥0∞) := by exact_mod_cast hA

end Bamler.MetricFlow
