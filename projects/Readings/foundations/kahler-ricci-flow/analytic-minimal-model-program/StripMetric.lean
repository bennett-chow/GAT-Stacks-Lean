/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripPotential
import RicciFlow.Analysis.Elliptic.AxisProduct
import RicciFlow.Analysis.Elliptic.VerticalDual

/-! # From the product metric to the strip tests

Use the frame inverse on the entire velocity, including the vertical
component. The product background splits, while the solution may
have nonzero mixed derivatives.
-/

open Set Filter Real
open scoped ContDiff Topology InnerProductSpace

namespace MeasureTheory

variable {X Z E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Smooth primitives in a product coordinate neighborhood. Here L
represents the spatial chart differential. The squared metric lengths
are evaluated using the full potential P. -/
def HasStripPrimitive (A : X × Z → H ≃L[ℂ] W × ℂ)
    (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ) (ι : E → X) (ζ : ℝ × ℝ → Z)
    (M : ℝ) (u : X × Z → ℝ) : Prop :=
  ∀ p ∈ U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ)),
    ∃ (a : E → ℝ) (P : E × ℝ × ℝ → ℝ) (L : E →L[ℝ] W),
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ P ∧ (∀ v, b p.1 v = spatialWeight J a v p.1) ∧
      (∀ᶠ z in 𝓝 p, P z = a z.1 + u (ι z.1, ζ z.2) + 2 * M * z.2.1 ^ 2) ∧
      ∀ v s t, ‖(A (ι p.1, ζ p.2)).symm (L v, ⟨s, t⟩)‖ ^ 2 =
        leviTest J P v s t p.1 p.2.1 p.2.2

variable [CompleteSpace H] [TopologicalSpace X] [TopologicalSpace Z]
  [MeasurableSpace X] [MeasurableSpace Z]
  {I Y B : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {D : I → LeviMean Y}
  {η : X × Z → Y} {f : Y → ℝ} {U : Set E} {R h M C : ℝ} {J : E → E}
  {b : E → E → ℝ} {ι : E → X} {ζ : ℝ × ℝ → Z}
  {m : (X × Z → ℝ) → Measure (X × Z)} {μ : Measure (X × Z)} {u : X × Z → ℝ}
  {A : X × Z → H ≃L[ℂ] W × ℂ}

/-- From the vertical dual and the strip primitive, obtain the same
vector in both the pairing formula and the metric formula. -/
theorem HasStripPrimitive.axis_product
    (data : HasStripPrimitive A U R J b ι ζ M u)
    {c : ℝ} (hc : 0 < c)
    (node : HasAxisNode B D η f h (M - C) c (fun y => (A y).verticalDual)
      (f ∘ η) u μ (m u)) :
    HasAxisProductChart B H D η f U R J b ι ζ m μ M C h u := by
  refine ⟨c, _, hc, node, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, P, _, ha, hs, _, eq, _⟩ := data p hp
    exact (leviTest_of_product_primitive J ha hs eq).1.contDiffWithinAt
  intro p hp v s t
  obtain ⟨a, P, L, ha, hs, hb, eq, length⟩ := data p hp
  refine ⟨(A (ι p.1, ζ p.2)).symm (L v, ⟨s, t⟩), ?_, ?_⟩
  · rw [ContinuousLinearEquiv.inner_verticalDual, ContinuousLinearEquiv.apply_symm_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [length, (leviTest_of_product_primitive J ha hs eq).2, hb]

end MeasureTheory
