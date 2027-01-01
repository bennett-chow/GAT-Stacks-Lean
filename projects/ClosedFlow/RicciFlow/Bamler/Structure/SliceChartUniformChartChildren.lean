/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartOscillationChart

/-! # Child of the uniform chart statement: one Riemannian slice

Statement only (open child of `SliceChartUniformChartStatement`). This is the
purely Riemannian content of the uniform chart, with no flow and no entropy:
on a closed Riemannian `4`-manifold, a point `x` with `|Rm| ≤ r⁻²` on `B(x, r)` and
`vol B(x, r) ≥ c r⁴` is the center of a smooth chart `ψ` on `B(0, ρ₀ r) ⊂ ℝ⁴`,
`(1 ± θ)`-isometric, in which every smooth `f` with `|∇f| ≤ K` and
`|∇²f| ≤ K / r` on `B(x, r)` has chart-derivative oscillation at most `θ`. The
constant `ρ₀` depends only on `c, K, θ`, and the chart does not depend on `f`.

Proposed route (scale `r = 1`): the local Cheeger–Gromov–Taylor estimate
(`intrInj_ge_vol_of_local_ball`) gives an injectivity radius `i(c) > 0` at `x`, and
`|Rm| ≤ 1` gives a local diffeomorphism (`intrinsicFrame_localOn_of_local_curvature`),
so `ψ = exp_x ∘ L`, with `L : ℝ⁴ → T_x M` a linear isometry, is a chart on
`B(0, ρ₀)` once `ρ₀ < i(c)`. The Jacobi-field Gronwall bounds
(`intrinsicJacobi_bounds`) give `(1 ± θ)` for small `ρ₀`. For the oscillation, with
`J` the Jacobi field along `γ(t) = exp_x(t L v)` with `J(0) = 0`, `J'(0) = L w`,
`D(f ∘ ψ)(v) w = df(J(1))`; then `u(t) = df(J(t))` satisfies
`u' = ∇²f(γ', J) + df(J')` and `(df(J'))' = ∇²f(γ', J') - df(R(J, γ')γ')`, so
`|D(f ∘ ψ)(v) w - df_x(L w)| ≤ C K (ρ₀ + ρ₀²) |w|`. No `∇Rm` bound is used. The
volume hypothesis is needed: a flat torus with a short circle satisfies every other
hypothesis and admits no injective chart of radius `ρ₀`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Uniform `(1 ± θ)` normal charts with chart-derivative oscillation control on one
closed Riemannian `4`-manifold, from `|Rm| ≤ r⁻²` and `vol B(x, r) ≥ c r⁴`. -/
def SliceChartUniformChartRiemannianStatement : Prop :=
  ∀ c K θ : ℝ, 0 < c → 0 < θ → ∃ ρ₀ : ℝ, ρ₀ ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [SigmaCompactSpace M] [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
    [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : M) (r : ℝ), 0 < r →
  (∀ y : M, riemannianEDistOf g x y < ENNReal.ofReal r → curvDerivNorm 0 g y ≤ r⁻¹ ^ 2) →
  ENNReal.ofReal (c * r ^ 4) ≤
    riemannianVolumeMeasure 𝓘(ℝ, E) M g {y | riemannianEDistOf g x y < ENNReal.ofReal r} →
  let g4 := g.transContinuousLinearEquiv e
  ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓘(ℝ, E)).transContinuousLinearEquiv e) (EuclideanSpace ℝ (Fin 4)) M ∞,
    ψ 0 = x ∧ Metric.ball 0 (ρ₀ * r) ⊆ ψ.source ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * r), ∀ ev,
      (1 - θ) * ‖ev‖ ^ 2 ≤ g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev) ∧
      g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        ≤ (1 + θ) * ‖ev‖ ^ 2) ∧
    ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ z : M, riemannianEDistOf g x z < ENNReal.ofReal r →
        g.inner z (gradientFun g f z) (gradientFun g f z) ≤ K ^ 2 ∧
        normSq0S g z 2 (hessTensorAt g f z) ≤ (K / r) ^ 2) →
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * r),
        DifferentiableAt ℝ (fun v => f (ψ v)) v ∧
        ‖fderiv ℝ (fun v => f (ψ v)) v - fderiv ℝ (fun v => f (ψ v)) 0‖ ≤ θ

end RicciFlow.Bamler.Structure
