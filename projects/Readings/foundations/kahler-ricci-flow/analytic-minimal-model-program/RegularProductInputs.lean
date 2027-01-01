/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularVolumeData
import RicciFlow.Analysis.Elliptic.FlatApproximation

/-! # Supplying the trace tests by the geometric volume law -/

open Set Function Filter
open scoped InnerProductSpace ContDiff

namespace MeasureTheory

variable {E X Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nearby inputs have smooth solutions on the chart. Tangent vectors
are represented in H isometrically for the new metric. Their flat component
is the complex pairing with the dual. The local determinant
and the chart values refer to the same product solution u. -/
def HasRegularProductInputs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ) (ι : E → X) (ζ : ℝ × ℝ → Z)
    (Q : Set (X × Z → ℝ)) (m : (X × Z → ℝ) → Measure (X × Z)) (μ : Measure (X × Z))
    (h M C : ℝ) (V : X → Z → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (a u : X × Z → ℝ) (w : X × Z → H),
    Continuous a ∧ (∀ᵐ x ∂μ, |a x - uncurry V x| ≤ ε) ∧
    SolvesExponentialStep Q m μ h a u ∧ HasRegularFlatNode h (M - C) ε c w a u μ (m u) ∧
    let f := fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)
    let D := U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ))
    ContDiffOn ℝ ∞ f D ∧
    ∀ p ∈ D, ∀ (v : E) (s t : ℝ), ∃ e : H,
      ‖⟪w (ι p.1, ζ p.2), e⟫_ℂ‖ ^ 2 = s ^ 2 + t ^ 2 ∧
      ‖e‖ ^ 2 = b p.1 v / 2 + Real.leviTest J f v s t p.1 p.2.1 p.2.2 + M * (s ^ 2 + t ^ 2)

variable [OpensMeasurableSpace (X × Z)]
  {U : Set E} {R h M C : ℝ} {J : E → E} {b : E → E → ℝ} {ι : E → X} {ζ : ℝ × ℝ → Z}
  {Q : Set (X × Z → ℝ)} {m : (X × Z → ℝ) → Measure (X × Z)}
  {μ : Measure (X × Z)} [μ.IsOpenPosMeasure] {V : X → Z → ℝ}

/-- For each nearby input, use the actual measure equation twice.
It supplies the scalar differential equation here. Its other use is
uniform stability in the approximation theorem. -/
theorem HasRegularProductInputs.smooth
    (data : HasRegularProductInputs H U R J b ι ζ Q m μ h M C V)
    (hm : IsLocalFixedMass Q m) (hh : 0 < h) :
    HasFlatSmoothInputs H U R J b ι ζ Q m μ h M C V := by
  obtain ⟨c, hc, nearby⟩ := data
  refine ⟨c, hc, fun ε he => ?_⟩
  obtain ⟨a, u, w, ha, err, sol, geometry, chart⟩ := nearby ε he
  exact ⟨a, u, w, ha.measurable, err, sol, (geometry.scalar hm hh ha sol).node_data hc, chart⟩

end MeasureTheory
