/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.EuclideanLocalCk

/-! # Smooth dependence of local flows on initial data, finite dimension

`FlowSmoothDependenceFDStatement` is `RicciFlow.Analysis.Manifold.FlowSmoothDependenceStatement`
(`TimeDependentFlowSmooth.lean`) with `[FiniteDimensional ℝ F]` added. It is proved here from
the foundation's `exists_confined_isLocalFlow_contDiffOn_of_contDiffOn` at order `k = ∞`:
a `C^∞` field on an open `U` has a local flow on a closed box that is `C^∞` there and stays
in `U`; restricting to the open box gives the statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.ODE

universe uF

/-- **Smooth dependence on initial data (finite dimension).** A `C^∞` vector field `f` on an
open subset `U` of a finite-dimensional real normed space has, near any `x₀ ∈ U`, a local flow
`α` on `B(x₀, r) × (-ε, ε)` with values in `U`, `α x 0 = x`, `∂ₜ α x t = f (α x t)`, which is
jointly `C^∞`. This is `FlowSmoothDependenceStatement` with `[FiniteDimensional ℝ F]`. -/
def FlowSmoothDependenceFDStatement : Prop :=
  ∀ (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [FiniteDimensional ℝ F]
    (f : F → F) (U : Set F), IsOpen U → ContDiffOn ℝ ∞ f U → ∀ x₀ ∈ U,
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : F → ℝ → F,
      (∀ x ∈ Metric.ball x₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
        α x t ∈ U ∧ HasDerivAt (α x) (f (α x t)) t) ∧
      ContDiffOn ℝ ∞ (fun z : F × ℝ => α z.1 z.2) (Metric.ball x₀ r ×ˢ Ioo (-ε) ε)

/-- **`FlowSmoothDependenceFDStatement` holds**, from the foundation's confined local flow of
a field that is `C^∞` on an open set. -/
theorem flowSmoothDependenceFD : FlowSmoothDependenceFDStatement.{uF} := by
  intro F _ _ _ _ f U hU hf x₀ hx₀
  obtain ⟨r, ε, hr, hε, Φ, hΦ, hΦs, hΦU⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_confined_isLocalFlow_contDiffOn_of_contDiffOn
      (k := ⊤) le_top hU hf hx₀
  have hbox : Metric.ball x₀ (r : ℝ) ×ˢ Ioo (-ε) ε ⊆ Metric.closedBall x₀ (r : ℝ) ×ˢ Icc (-ε) ε :=
    prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self
  refine ⟨r, hr, ε, hε, fun x t => Φ (x, t), ?_, hΦs.mono hbox⟩
  intro x hx
  have hx' := Metric.ball_subset_closedBall hx
  refine ⟨hΦ.apply_initial x hx', fun t ht => ⟨hΦU (hbox ⟨hx, ht⟩), ?_⟩⟩
  exact (hΦ.hasDerivWithinAt x hx' t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end RicciFlow.Analysis.ODE
