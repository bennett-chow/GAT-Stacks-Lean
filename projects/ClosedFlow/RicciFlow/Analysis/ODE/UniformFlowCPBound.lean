/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniform `C^p` bounds for flows of `C^p`-small time-dependent fields (statement)

`UniformFlowCPBoundStatement` is a generic ODE statement, not proved here: a time-dependent field
`X` on `ℝ × V` that is smooth near the compact tube `T = [s₀ - ρ, s₀ + ρ] × B̄_ρ(K)` and
`C^p`-small on `T` (with a smallness `ε` depending only on `s₀, ρ, K, p`) has a flow map
`Θ(σ, z) = (s₀ + σ, θ(σ, z))`, `θ(0, z) = z`, `∂_σ θ(σ, z) = X(Θ(σ, z))`, smooth on an open
product `(-η', η') × V'` with `η' > η` and `K ⊆ V'`, mapping `[-η, η] × K` into `T`, with
`‖D^r Θ‖ ≤ B` on `[-η, η] × K` for `1 ≤ r ≤ p`, where `η` depends only on `s₀, ρ, K` and `B` only
on `s₀, ρ, K, p` (not on `X`).

*Why it is true.* Take `η = ρ / 2` and `ε ≤ 1 / 4`. Since `|X| ≤ ε` on `T` and `X` is
`ε`-Lipschitz there, Picard–Lindelöf gives the solution from `z ∈ B_{ρ/4}(K)` for
`|σ| < 3ρ/4`, staying within `ερ ≤ ρ / 4` of `z`, hence in `T`; smooth dependence on initial
data (`flowSmoothDependenceFD`) gives joint smoothness. The `z`-derivatives `D_z^j θ` solve the
variational equations `∂_σ D_z θ = D X(Θ) D_z θ` and, for `j ≥ 2`, linear equations with
inhomogeneities that are Faà di Bruno polynomials in `D^{≤ j} X(Θ)` and `D_z^{< j} θ`; by
Gronwall with `‖D^{≤ p} X‖ ≤ ε` on `T` they are bounded on `|σ| ≤ η` by constants depending on
`j, ε, η` only. Mixed derivatives with a `σ`-derivative reduce, by `∂_σ θ = X(Θ)`, to
derivatives of `X ∘ Θ` of lower `σ`-order, bounded by Faà di Bruno.
-/

set_option autoImplicit false
open Set Metric
open scoped ContDiff Topology

namespace RicciFlow.Analysis.ODE

universe uV

/-- **Uniform `C^p` bounds for flows of `C^p`-small fields** (generic; see the module
docstring). -/
def UniformFlowCPBoundStatement : Prop :=
  ∀ (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s₀ ρ : ℝ) (K : Set V), 0 < ρ → IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ,
      ∀ (X : ℝ × V → V) (W : Set (ℝ × V)), IsOpen W →
        Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K ⊆ W → ContDiffOn ℝ ∞ X W →
        (∀ q ∈ Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K, ∀ r : ℕ, r ≤ p →
          ‖iteratedFDeriv ℝ r X q‖ ≤ ε) →
        ∃ η' : ℝ, η < η' ∧ ∃ V' : Set V, IsOpen V' ∧ K ⊆ V' ∧ ∃ Θ : ℝ × V → ℝ × V,
          ContDiffOn ℝ ∞ Θ (Ioo (-η') η' ×ˢ V') ∧
          MapsTo Θ (Icc (-η) η ×ˢ K) (Icc (s₀ - ρ) (s₀ + ρ) ×ˢ cthickening ρ K) ∧
          (∀ q ∈ Ioo (-η') η' ×ˢ V', Θ q ∈ W ∧ (Θ q).1 = s₀ + q.1 ∧
            Θ (0, q.2) = (s₀, q.2) ∧
            HasDerivAt (fun σ => (Θ (σ, q.2)).2) (X (Θ q)) q.1) ∧
          ∀ q ∈ Icc (-η) η ×ˢ K, ∀ r : ℕ, 1 ≤ r → r ≤ p → ‖iteratedFDeriv ℝ r Θ q‖ ≤ B

end RicciFlow.Analysis.ODE
