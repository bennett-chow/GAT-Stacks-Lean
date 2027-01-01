/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import RicciFlow.Analysis.Elliptic.NormalTrace
import RicciFlow.Analysis.Elliptic.LeviExtension
import RicciFlow.Analysis.Elliptic.FlatProduct

/-! # Constructing the flat trace approximations from nearby equations

Control the old inputs in value and curvature. Control the new solutions
by the same equation and the directional Ricci identity on the regular
locus. This suffices for arbitrary compact tests of the corrected output.
-/

open Set Function Filter
open scoped InnerProductSpace ContDiff

namespace MeasureTheory

variable {E X Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [TopologicalSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nearby inputs have smooth solutions on the chart. Tangent vectors
are represented in H isometrically for the new metric. Their flat component
is the complex pairing with the dual. No estimate of this pairing is assumed. -/
def HasFlatSmoothInputs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Set E) (R : ℝ) (J : E → E) (b : E → E → ℝ) (ι : E → X) (ζ : ℝ × ℝ → Z)
    (Q : Set (X × Z → ℝ)) (m : (X × Z → ℝ) → Measure (X × Z)) (μ : Measure (X × Z))
    (h M C : ℝ) (V : X → Z → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (a u : X × Z → ℝ) (w : X × Z → H),
    Measurable a ∧ (∀ᵐ x ∂μ, |a x - uncurry V x| ≤ ε) ∧
    SolvesExponentialStep Q m μ h a u ∧ Real.HasFlatNodeData h (M - C) ε c w ∧
    let f := fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)
    let D := U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ))
    ContDiffOn ℝ ∞ f D ∧
    ∀ p ∈ D, ∀ (v : E) (s t : ℝ), ∃ e : H,
      ‖⟪w (ι p.1, ζ p.2), e⟫_ℂ‖ ^ 2 = s ^ 2 + t ^ 2 ∧
      ‖e‖ ^ 2 = b p.1 v / 2 + Real.leviTest J f v s t p.1 p.2.1 p.2.2 + M * (s ^ 2 + t ^ 2)

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace (X × Z)] [Nonempty (X × Z)]
  {U : Set E} {R h M C : ℝ} {J : E → E} {b : E → E → ℝ} {ι : E → X} {ζ : ℝ × ℝ → Z}
  {Q : Set (X × Z → ℝ)} {m : (X × Z → ℝ) → Measure (X × Z)}
  {μ : Measure (X × Z)} [μ.IsOpenPosMeasure] {V W : X → Z → ℝ}

/-- Order controls the error in the actual output, while the line tests
supply the trace comparison. A cutoff can be made after choosing a compact
test and does not affect any of the second derivatives there. -/
theorem HasFlatSmoothInputs.approximate
    (data : HasFlatSmoothInputs H U R J b ι ζ Q m μ h M C V)
    (ho : IsOpen U) (hi : Continuous ι) (hz : Continuous ζ) (hh : 0 < h)
    (hm : IsLocalFixedMass Q m) (hv : Measurable (uncurry V))
    (node : SolvesExponentialStep Q m μ h (uncurry V) (uncurry W)) :
    HasFlatProductApproximations U R J b ι ζ h M C W := by
  obtain ⟨c, hc, smooth⟩ := data
  refine ⟨c, hc, fun K hk sub ε he => ?_⟩
  obtain ⟨a, u, w, ha, err, sol, geo, hf, rep⟩ := smooth ε he
  have hu : Continuous (fun p : E × ℝ × ℝ => u (ι p.1, ζ p.2)) :=
    (hm.continuous u sol.1).comp ((hi.comp continuous_fst).prodMk (hz.comp continuous_snd))
  obtain ⟨g, hg, eq⟩ := Real.exists_smooth_near_compact hu hf
    (ho.prod (isOpen_Ioo.prod isOpen_univ)) hk sub
  refine ⟨fun y => ‖w y‖ ^ 2, g, geo.trace_comparison, hg, fun p hp => ?_⟩
  have same := eq p hp
  constructor
  · rw [same.eq_of_nhds]
    exact sol.abs_sub_le node hm hh ha hv err (ι p.1, ζ p.2)
  · intro v s t
    obtain ⟨e, flat, metric⟩ := rep p (sub hp) v s t
    rw [Real.leviTest_congr same J v s t, ← metric]
    exact flat.ge.trans (Complex.flat_component_le _ _)

end MeasureTheory
