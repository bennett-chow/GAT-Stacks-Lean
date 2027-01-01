/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartUniformChartChildren
import RicciFlow.Geometry.Exponential.Complete

/-! # Children of the one-slice Riemannian uniform chart

Statements only. `SliceChartUniformChartRiemannianStatement` splits into two
independent pieces, joined through the actual exponential map `exp_x ∘ L`, with
`L : ℝ⁴ → T_x M` a linear isometry for `g`:

* `SliceChartNormalChartStatement` (first order, no `f`): from `|Rm| ≤ r⁻²` and
  `vol B(x, r) ≥ c r⁴`, a smooth chart `ψ` on `B(0, ρ r)`, `(1 ± θ)`-isometric for
  the model-changed metric, which agrees with `exp_x ∘ L` on that ball.
* `SliceChartNormalOscillationStatement` (second order, no injectivity): for every
  `g`-isometry `L`, every smooth `f` with `|∇f| ≤ K` and `|∇²f| ≤ K / r` on `B(x, r)`
  has `‖D(f ∘ exp_x ∘ L)(v) - D(f ∘ exp_x ∘ L)(0)‖ ≤ θ` for `|v| < ρ r`. No volume
  bound is used: the estimate is along the radial geodesics, through the Jacobi
  fields `J` with `J(0) = 0`, `J'(0) = L w`. With `u = df(J)`,
  `u' = ∇²f(γ', J) + df(J')` and `(df(J'))' = ∇²f(γ', J') - df(R(J, γ')γ')`, so the
  oscillation is at most `C K (ρ + ρ²)`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Child (normal chart).** A `(1 ± θ)` chart of radius `ρ r` from `|Rm| ≤ r⁻²` and
`vol B(x, r) ≥ c r⁴`, which is `exp_x ∘ L` on its ball for a `g`-isometry `L`. -/
def SliceChartNormalChartStatement : Prop :=
  ∀ c θ : ℝ, 0 < c → 0 < θ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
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
  ∃ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] E,
    (∀ v, g.inner x (L v) (L v) = ‖v‖ ^ 2) ∧
    ψ 0 = x ∧ Metric.ball 0 (ρ₀ * r) ⊆ ψ.source ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * r),
      ψ v = expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v)) ∧
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * r), ∀ ev,
      (1 - θ) * ‖ev‖ ^ 2 ≤ g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev) ∧
      g4.inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e) ψ v ev)
        ≤ (1 + θ) * ‖ev‖ ^ 2)

/-- **Child (normal-coordinate oscillation).** Under `|Rm| ≤ r⁻²` on `B(x, r)`, every
smooth `f` with `|∇f| ≤ K` and `|∇²f| ≤ K / r` on `B(x, r)` has
`‖D(f ∘ exp_x ∘ L)(v) - D(f ∘ exp_x ∘ L)(0)‖ ≤ θ` for `|v| < ρ r` and every
`g`-isometry `L : ℝ⁴ → T_x M`. The radius depends only on `K` and `θ`. -/
def SliceChartNormalOscillationStatement : Prop :=
  ∀ K θ : ℝ, 0 < θ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (r : ℝ), 0 < r →
  (∀ y : M, riemannianEDistOf g x y < ENNReal.ofReal r → curvDerivNorm 0 g y ≤ r⁻¹ ^ 2) →
  ∀ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] E, (∀ v, g.inner x (L v) (L v) = ‖v‖ ^ 2) →
  ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (∀ z : M, riemannianEDistOf g x z < ENNReal.ofReal r →
      g.inner z (gradientFun g f z) (gradientFun g f z) ≤ K ^ 2 ∧
      normSq0S g z 2 (hessTensorAt g f z) ≤ (K / r) ^ 2) →
    ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₁ * r),
      DifferentiableAt ℝ (fun v => f (expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v))) v ∧
      ‖fderiv ℝ (fun v => f (expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v))) v -
        fderiv ℝ (fun v => f (expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v))) 0‖ ≤ θ

end RicciFlow.Bamler.Structure
