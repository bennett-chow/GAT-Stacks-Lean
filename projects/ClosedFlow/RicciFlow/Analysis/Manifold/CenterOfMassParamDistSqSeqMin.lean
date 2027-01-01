/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CenterOfMassParamBranch
import RicciFlow.Analysis.Manifold.CoordGeodesicMin

/-! # Statement M4 of the ODE route to A1 (stated only)

`G2SeqGeodesicMinimizingStatement` is the sequence version of
`CoordGeodesicMinimizingStatement`: one radius `ρ`, independent of `k`, below which the
`G k (s, ·)`-geodesics from `p` minimise, for all large `k`. It is stated here for review, as
the minimisation ingredient of `G2NormalCoordStatement` (`CenterOfMassParamDistSqConv`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-- **M4 (stated only): uniform minimisation of short geodesics along the sequence.** Under the
hypotheses of G2, with each `G k` symmetric, each `q₀ ∈ Ω` has `ρ > 0` such that for large `k`,
`s ∈ B(s₀, ρ)`, `p ∈ B(x₀, ρ)` and `‖w‖ < ρ`, every `G k (s, ·)`-geodesic `γ` on `[0, 1]` in the
slice with `γ 0 = p`, `γ' 0 = w` has `d_{k,s}(γ 1, p)² = G k (s, p) w w`. -/
def G2SeqGeodesicMinimizingStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (G : ℕ → ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (Ginf : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ),
    IsCoordMetricOn Ω Ginf →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ k in atTop, ∀ q ∈ K, ContDiffAt ℝ ∞ (G k) q) →
    MapCInfConvergenceOnCompacts Ω G Ginf →
    (∀ k q (v w : E), G k q v w = G k q w v) →
    ∀ q₀ ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
      ∀ s ∈ Metric.ball q₀.1 ρ, ∀ p ∈ Metric.ball q₀.2 ρ, ∀ w : E, ‖w‖ < ρ →
        ∀ γ γ' : ℝ → E, IsCoordGeodesic {x | (s, x) ∈ Ω} (fun x => G k (s, x)) γ γ' →
          γ 0 = p → γ' 0 = w → coordDistSq Ω (G k) s (γ 1) p = G k (s, p) w w

end RicciFlow.Analysis.Manifold
