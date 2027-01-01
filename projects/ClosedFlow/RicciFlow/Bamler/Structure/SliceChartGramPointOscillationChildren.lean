/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivative

/-! # Statement: time variation of the gradient pairing under Ricci flow

Statement only (open child of `sliceChartGramPointOscillation_of_window`).
For caloric functions `f_i` along a Ricci flow `∂_t g = -2 Ric`, the gradient
pairing `G_ij = g(∇f_i, ∇f_j)` evolves by
`∂_t G_ij = 2 Ric(∇f_i, ∇f_j) + g(∇Δf_i, ∇f_j) + g(∇f_i, ∇Δf_j)`.
In dimension four `|∇Δf| ≤ 2 |∇³f|`, so `|∂_t G_ij| ≤ 2 Λ C² + 4 C L` when
`|Ric| ≤ Λ`, `|∇f_i| ≤ C` and `|∇³f_i| ≤ L`, measured with the metric of the
same time at one fixed point. Integrating in time over `[a, b]` gives the bound.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- **Time-Lipschitz bound for the gradient pairing of caloric functions.** On a regular
time interval `[a, b]` of a four-dimensional closed Ricci flow, let `f₀, f₁` be jointly
smooth solutions of the heat equation `∂_t f = Δ_{g_t} f`. If at the fixed point `x`
and every time `σ ∈ [a, b]` one has `|Ric| ≤ Λ`, `|∇fᵢ|² ≤ C²` and `|∇³fᵢ| ≤ L`, then the
gradient pairing at `x` changes between `a` and `b` by at most
`K (Λ C² + C L) (b - a)`, with a universal constant `K`. -/
def SliceChartGramTimeDerivativeStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (a b : ℝ), a ≤ b → Icc a b ⊆ X.domain.regular →
  ∀ f : Fin 2 → ℝ → X.data.M → ℝ,
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry (f i)) (Icc a b ×ˢ univ)) →
  (∀ i σ, σ ∈ Icc a b → ∀ x, HasDerivWithinAt (fun σ' => f i σ' x)
    (sliceLaplacian X.data.S.base.metric σ (f i σ) x) (Icc a b) σ) →
  ∀ (x : X.data.M) (Λ C L : ℝ), 0 ≤ C →
  (∀ σ ∈ Icc a b,
    Real.sqrt (normSq0S (X.data.S.base.metric σ) x 2 (X.data.S.ricciAt σ x)) ≤ Λ ∧
    ∀ i, (X.data.S.base.metric σ).inner x (gradientFun (X.data.S.base.metric σ) (f i σ) x)
        (gradientFun (X.data.S.base.metric σ) (f i σ) x) ≤ C ^ 2 ∧
      funDerivNorm (X.data.S.base.metric σ) 3 (f i σ) x ≤ L) →
  ∀ i j : Fin 2,
  |(X.data.S.base.metric b).inner x (gradientFun (X.data.S.base.metric b) (f i b) x)
      (gradientFun (X.data.S.base.metric b) (f j b) x) -
    (X.data.S.base.metric a).inner x (gradientFun (X.data.S.base.metric a) (f i a) x)
      (gradientFun (X.data.S.base.metric a) (f j a) x)| ≤
    K * (Λ * C ^ 2 + C * L) * (b - a)

end RicciFlow.Bamler.Structure
