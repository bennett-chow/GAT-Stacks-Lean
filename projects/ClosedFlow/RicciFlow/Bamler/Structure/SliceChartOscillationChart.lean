/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationCore
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Statement: uniform almost isometric charts with second-order control

Statement only (open child of `SliceChartOscillationStatement`). At a pole
`(q, t)` with curvature radius at least `s` and pointed Nash entropy at least
`-A`, every point `x` of the time-`t` ball of radius `s / 5` is the center of
a smooth chart `ψ` on `B(0, ρ₀ s) ⊂ ℝ⁴`, `(1 ± θ)`-isometric for `g(t)`, such
that for every smooth `f` with `g(∇f, ∇f) ≤ K²` and `|∇²f|² ≤ (K / s)²` on the
time-`t` ball of radius `s / 4` about `q`, the chart derivative `D(f ∘ ψ)` varies
by at most `θ` over the chart ball. The constants `η₀, ρ₀` depend only on
`A, K, θ`, and the chart does not depend on `f`.

Proposed route (scale `s = 1`): `|Rm| ≤ 1` on `B_t(q, 1)` for times
`|t' - t| ≤ 1` from the two-sided curvature radius, so Shi's local estimate
gives `|∇Rm| ≤ C` at time `t` on a smaller ball; volume noncollapsing at `q`
at scale `3/5` from the entropy bound (Bamler's noncollapsing; the Nash
entropy is nonincreasing in the age, so `η ≤ 1` suffices), transferred to `x`
and to small scales by Bishop-Gromov inside `B_t(x, 4/5)`, hence an injectivity
radius bound `c(A)` (Cheeger). Then normal coordinates `ψ = exp_x ∘ (isometry)`
of radius `ρ₀` are `(1 ± θ)`-isometric (Rauch) with Christoffel symbols `O(1)`
(this uses `∇Rm`; harmonic coordinates would need only `Ric` and the
injectivity radius), and `D²(f ∘ ψ) = ∇²f(dψ, dψ) + df(∇dψ)` is `O(K)`, so
the oscillation of `D(f ∘ ψ)` over radius `ρ₀` is `O(K ρ₀) ≤ θ`. The chart
image lies in `B_t(q, 1/4)` once `√(1 + θ) ρ₀ < 1/20`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Uniform `(1 ± θ)` charts near the pole in which every function with
scale-invariant gradient and Hessian bounds has chart derivative oscillation
at most `θ`; constants before the row. -/
def SliceChartUniformChartStatement : Prop :=
  ∀ A K θ : ℝ, 0 < θ → ∃ η₀ ρ₀ : ℝ, 0 < η₀ ∧ ρ₀ ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (q : X.data.M) (t η s : ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  let g := X.data.S.base.metric t
  let g4 := g.transContinuousLinearEquiv e
  ∀ x : X.data.M, riemannianEDistOf g q x < ENNReal.ofReal (s / 5) →
  ∃ ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((𝓘(ℝ, E)).transContinuousLinearEquiv e) (EuclideanSpace ℝ (Fin 4)) X.data.M ∞,
    ψ 0 = x ∧ Metric.ball 0 (ρ₀ * s) ⊆ ψ.source ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s), ∀ ev,
      (1 - θ) * ‖ev‖ ^ 2 ≤ g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev) ∧
      g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        ≤ (1 + θ) * ‖ev‖ ^ 2) ∧
    ∀ f : X.data.M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
      (∀ z : X.data.M, riemannianEDistOf g q z < ENNReal.ofReal (s / 4) →
        g.inner z (gradientFun g f z) (gradientFun g f z) ≤ K ^ 2 ∧
        normSq0S g z 2 (hessTensorAt g f z) ≤ (K / s) ^ 2) →
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
        DifferentiableAt ℝ (fun v => f (ψ v)) v ∧
        ‖fderiv ℝ (fun v => f (ψ v)) v - fderiv ℝ (fun v => f (ψ v)) 0‖ ≤ θ

end RicciFlow.Bamler.Structure
