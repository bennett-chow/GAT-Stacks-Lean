/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationCore
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian

/-! # Statement: interior gradient and Hessian bounds for the transformed coordinates

Statement only (open child of `SliceChartOscillationStatement`). Under the
hypotheses of the slice-chart lemma, the time-`t` transformed coordinates
`ŷ = B (y - y(q, t))` satisfy the scale-invariant interior bounds
`|∇ŷᵢ|² ≤ C²` and `|∇²ŷᵢ|² ≤ (C / s)²` on the time-`t` ball of radius `s / 4`
about the pole, with `C, η₁` depending only on `A`.

The Hessian is the covariant Hessian tensor `hessTensorAt` of the time-`t`
metric, measured by the tensor fiber norm `normSq0S _ _ 2`, the same pair that
occurs in the Bochner identity `heat_gradient_sq_evolution`. The gradient
norm is `g(∇f, ∇f)`.

Proposed route (scale `s = 1`): `sliceChartCoordinateBoundStatement` gives
`|ŷ| ≤ C(A)` on `d_t(q, ·) < 3/10`, `|t' - t| ≤ h₀`; the coordinates are
caloric there (`IsStrongSplittingMap.heat`, linear transforms preserve the
heat equation); the curvature radius gives `|Rm| ≤ 1` on the cylinder. A
Shi/Bernstein-type interior estimate for the heat equation under Ricci flow
with bounded curvature (cutoff maximum principle for `|∇u|²`, then for
`|∇²u|²`, using Shi's bound on `∇Rm`) yields the claim at the top time `t`.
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

/-- Scale-invariant interior gradient and covariant Hessian bounds at the pole
time for strongly split transformed coordinates, constants before the row. -/
def SliceChartInteriorDerivativeStatement : Prop :=
  ∀ A : ℝ, ∃ C η₁ : ℝ, 0 < C ∧ 0 < η₁ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ (q : X.data.M) (t η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  t ∈ Icc (-2 : ℝ) (-1) → η ∈ Ioc (0 : ℝ) η₁ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart t η s →
  splittingStart 0 δ 1 ≤ splittingStart t η s →
  t + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q t →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
  IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
    (splittingLinearAction B (poleShiftedCoordinates y t q)) →
  let g := X.data.S.base.metric t
  let yt : Fin 2 → X.data.M → ℝ := fun i =>
    splittingLinearAction B (poleShiftedCoordinates y t q) i t
  ∀ (i : Fin 2) (z : X.data.M), riemannianEDistOf g q z < ENNReal.ofReal (s / 4) →
    g.inner z (gradientFun g (yt i) z) (gradientFun g (yt i) z) ≤ C ^ 2 ∧
    normSq0S g z 2 (hessTensorAt g (yt i) z) ≤ (C / s) ^ 2

end RicciFlow.Bamler.Structure
