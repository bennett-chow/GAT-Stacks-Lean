/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapStageDensityHyp

/-!
# The density modulus at the base point of a chart flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23, the `r_*(α)` clause (TeX l.5465–5476) and Claim 9.23.2 (l.5540–5592). The `r_*(α)`
lane, the interface of checkpoint RS-B.

The margin form of the `r_*(α)` clause needs a stage mass fixed by `α` (RS-C, proof repair M9 in
`Lemma923RStarMass`: the printed Claim 9.23.2 bounds the mass by a quantity of `X^∞` and uses `α`
only in its last step, "by standard parabolic derivative estimates", l.5590). The route here
spreads the lower bound `v^i(x_i) ≥ α` at one point to a ball whose radius is fixed by the bounds
of Definition 9.20 alone; this is not a step the paper carries out.
`ChartFlow.DensityModulus n hr αv a c₀` says that `c₀` is such a radius for the chart flows with
the bounds of Definition 9.20 at `(r, αv)` and for the densities in the format of
`Lemma923Map.chartFlowDensity_spec`: smooth nonnegative solutions of the conjugate heat equation
`-∂_σ u = Δu - Ru` on the base ball over the convergence window `((-r² + r²/3)/2, r²/3)`, with
slice mass at most `1`. If `u(0, centre) ≥ a`, then `u(0, ·) ≥ a/2` on the ball of radius `c₀`
about the centre.

## Main definitions

- `ChartFlow.DensityModulus`: the predicate above.
- `ChartFlow.DensityModulus.mono`: it passes to smaller radii.

## Labels

`DensityModulus` is **D**. `DensityModulus.mono` is **P**.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **The density modulus `c₀`** at scale `r` and volume constant `αv`, for the threshold `a`:
for every chart flow with the bounds of Definition 9.20 at `(r, αv)` and every smooth nonnegative
solution `u` of the conjugate heat equation `-∂_σ u = Δu - Ru` on the base ball of radius `r`
over the window `((-r² + r²/3)/2, r²/3)` with slice mass at most `1`, `u(0, centre) ≥ a` gives
`u(0, x) ≥ a/2` for every `x` within `c₀` of the centre in the metric at time `0`. -/
def DensityModulus (n : ℕ) {r : ℝ} (hr : 0 < r) (αv a c₀ : ℝ) : Prop :=
  ∀ cf : ChartFlow.{u} n, cf.Bounds r αv →
    ∀ u : ℝ → baseBall cf.metric cf.time cf.point r → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3) ×ˢ univ) →
    (∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x,
      HasDerivAt (fun σ' => u σ' x)
        (-(laplacian (LeviCivita ((ballSolution cf.metric cf.time cf.point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ))
          ((ballSolution cf.metric cf.time cf.point r (r ^ 2) (pow_pos hr 2)).base.metric σ)
          (u σ) x -
          metricScalarAt ((ballSolution cf.metric cf.time cf.point r (r ^ 2)
            (pow_pos hr 2)).base.metric σ) x * u σ x)) σ) →
    (∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3), ∀ x, 0 ≤ u σ x) →
    (∀ σ ∈ Ioo ((-(r ^ 2) + r ^ 2 / 3) / 2) (r ^ 2 / 3),
      ∫⁻ x, ENNReal.ofReal (u σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (baseBall cf.metric cf.time cf.point r)
          ((ballSolution cf.metric cf.time cf.point r (r ^ 2) (pow_pos hr 2)).base.metric σ) ≤
        ENNReal.ofReal 1) →
    a ≤ u 0 (baseBallCenter cf.metric cf.time cf.point hr) →
    ∀ x, riemannianEDistOf ((ballSolution cf.metric cf.time cf.point r (r ^ 2)
        (pow_pos hr 2)).base.metric 0) (baseBallCenter cf.metric cf.time cf.point hr) x <
        ENNReal.ofReal c₀ →
      a / 2 ≤ u 0 x

/-- A density modulus passes to every smaller radius. -/
theorem DensityModulus.mono {n : ℕ} {r : ℝ} {hr : 0 < r} {αv a c₀ c₁ : ℝ}
    (h : DensityModulus.{u} n hr αv a c₀) (hc : c₁ ≤ c₀) : DensityModulus.{u} n hr αv a c₁ :=
  fun cf hb u hu hd hnn hm ha x hx =>
    h cf hb u hu hd hnn hm ha x (hx.trans_le (ENNReal.ofReal_le_ofReal hc))

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

end
