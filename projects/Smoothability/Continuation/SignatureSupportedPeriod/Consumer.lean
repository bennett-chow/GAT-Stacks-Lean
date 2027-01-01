import Continuation.SignatureSupportedPeriod.All

/-! The local positive fundamental-class condition gives the period on a supported four-form. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham
open scoped Manifold ContDiff
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
example (o : ManifoldOrientation I₄ M 4) {μ : smoothSingularHomology I₄ M 4}
    (hμ : IsSmoothFundamentalClass o μ) (ψ : OrientedBallParam 3 o)
    (η : DifferentialForm I₄ M 4) (hs : formTSupport η ⊆ ψ.toFun '' Metric.ball 0 (1 / 8)) :
    ∃ z : smoothCycles I₄ M 4, And (smoothCycleClass 4 z = μ)
      (kroneckerChain I₄ M 4 (deRhamCochainMap 4 η) z = integralSimplex η ψ.simplex) := by
  obtain ⟨z, hz, hloc⟩ := hμ
  exact ⟨z, hz, kroneckerChain_eq_integralSimplex_of_locRelClass_eq z ψ (by norm_num)
    (hloc ψ _ (by norm_num) (by norm_num)) η hs⟩
