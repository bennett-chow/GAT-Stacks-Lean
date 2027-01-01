/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.AxisNode
import RicciFlow.Analysis.Elliptic.MeasuredProduct

/-! # Product chart data with a flat coordinate lift -/

open Set Real
open scoped InnerProductSpace ContDiff

namespace MeasureTheory

variable {E X Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Use the normal primitive and flat lift to register the line
in the intermediate mean class. -/
def HasAxisProductChart (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D₀ : I → Real.LeviMean Y) (η : X × Z → Y) (g : Y → ℝ)
    (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ) (ι : E → X) (ζ : ℝ × ℝ → Z)
    (m : (X × Z → ℝ) → Measure (X × Z)) (μ : Measure (X × Z))
    (M C k : ℝ) (u : X × Z → ℝ) : Prop :=
  ∃ (c : ℝ) (w : X × Z → H), 0 < c ∧ HasAxisNode B D₀ η g k (M - C) c w (g ∘ η) u μ (m u) ∧
    let f := fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)
    let D := U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ))
    ContDiffOn ℝ ∞ f D ∧
    ∀ p ∈ D, ∀ (v : E) (s t : ℝ), ∃ e : H,
      ‖⟪w (ι p.1, ζ p.2), e⟫_ℂ‖ ^ 2 = s ^ 2 + t ^ 2 ∧
      ‖e‖ ^ 2 = b p.1 v / 2 + Real.leviTest J f v s t p.1 p.2.1 p.2.2 + M * (s ^ 2 + t ^ 2)

/-- The original solution and all its geometric identifications
are preserved. Only the verification of the scalar changes. -/
theorem HasAxisProductChart.measured [T2Space Y] [BorelSpace Y]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {D₀ : I → LeviMean Y}
    {η : X × Z → Y} {g : Y → ℝ} {U : Set E} {R k M C : ℝ} {J : E → E}
    {b : E → E → ℝ} {ι : E → X} {ζ : ℝ × ℝ → Z}
    {m : (X × Z → ℝ) → Measure (X × Z)} {μ : Measure (X × Z)} {u : X × Z → ℝ}
    (data : HasAxisProductChart B H D₀ η g U R J b ι ζ m μ M C k u)
    (cg : Continuous g) : HasMeasuredProductChart H D₀ η g U R J b ι ζ m μ M C k u := by
  obtain ⟨c, w, hc, node, rest⟩ := data
  exact ⟨c, w, hc, node.measured cg, rest⟩

end MeasureTheory
