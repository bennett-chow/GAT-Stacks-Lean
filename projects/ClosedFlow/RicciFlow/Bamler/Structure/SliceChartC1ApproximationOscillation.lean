/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationCore

/-! # Statement: uniform almost isometric charts with small derivative oscillation

Statement only (open child of `SliceChartC1ApproximationStatement`). Under the
hypotheses of the slice-chart lemma, every point `x` of the time-`t` ball of
radius `s/5` about the pole is the center of a smooth chart `ψ` on
`B(0, ρ₀ s) ⊂ ℝ⁴`, `(1 ± θ)`-isometric for `g(t)`, in which the chart
derivative of the transformed coordinates varies by at most `θ` from its value
at the center. Here `η₀, ρ₀` depend only on `A` and `θ`.

Mathematically this is a scale-invariant `C²` estimate. With `s = 1`:
`sliceChartCoordinateBoundStatement` bounds the coordinates by `C(A)` on a
parabolic cylinder about `(x, t)`; interior (Shi/Bernstein-type) estimates for
the heat equation under `|Rm| ≤ 1` give `|∇ŷ| + |∇²ŷ| ≤ C(A)` at time `t`
near `x`; the entropy bound gives volume noncollapsing and hence an
injectivity radius bound `c(A)`, so normal (or harmonic) coordinates of radius
`ρ₀` are `(1 ± θ)` isometric with Christoffel symbols `O(ρ₀)`. Then
`D²(ŷ ∘ ψ) = ∇²ŷ + Γ ∗ ∇ŷ` is `O(1)` on the chart ball, and the oscillation of
`D(ŷ ∘ ψ)` over radius `ρ₀` is `O(ρ₀) ≤ θ`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Uniform almost isometric ambient charts near the pole in which the chart
derivative of the transformed coordinates has oscillation at most `θ`. -/
def SliceChartOscillationStatement : Prop :=
  ∀ A θ : ℝ, 0 < θ → ∃ η₀ ρ₀ : ℝ, 0 < η₀ ∧ ρ₀ ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ (q : X.data.M) (t η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  splittingStart 0 δ 1 ≤ splittingStart t η s →
  t + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) →
  let g4 := (X.data.S.base.metric t).transContinuousLinearEquiv e
  let yt : Fin 2 → X.data.M → ℝ := fun i =>
    splittingLinearAction B (poleShiftedCoordinates y t q) i t
  ∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (s / 5) →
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
    (∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
      DifferentiableAt ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) v ∧
      ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) v -
        fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) 0‖ ≤ θ)

end RicciFlow.Bamler.Structure
