/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartAmbientApproximationCore

/-! # Statement: pointwise gradient Gram closeness at the pole time

Statement only (open child of `SliceChartC1ApproximationStatement`). Bamler III
(arXiv:2009.03243v2), Lemma `Lem_almost_eucl_slice_loc` (b), in the form
needed off the level set: under the hypotheses of the slice-chart lemma, the
time-`t` gradients of the transformed coordinates are `ε`-orthonormal at every
point of the time-`t` ball of radius `s/5` about the pole, once `η ≤ η₀(A, ε)`.

The strong-splitting hypothesis only controls an integrated, kernel-weighted
Gram error on the past band `[t - η⁻¹ s², t - η s²]`. The source argues by
contradiction and compactness: the flows on `P(q, t; s)` subconverge smoothly
(curvature radius `≥ s`, entropy `≥ -A`), the coordinates subconverge in `C^∞`
by the coordinate bound `sliceChartCoordinateBoundStatement` and interior
estimates, the conjugate kernels converge to a positive limit, so the limit
coordinates have identity Gram matrix on the past band, hence are a precise
local splitting there, and this persists to the pole time.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Near the pole, the time-`t` gradients of strongly split transformed
coordinates are `ε`-orthonormal, with `η₀` depending only on `A` and `ε`. -/
def SliceChartGramPointStatement : Prop :=
  ∀ A ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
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
  let g := X.data.S.base.metric t
  let yt : Fin 2 → X.data.M → ℝ := fun i =>
    splittingLinearAction B (poleShiftedCoordinates y t q) i t
  ∀ x : X.data.M, riemannianEDistOf g q x < ENNReal.ofReal (s / 5) →
  ∀ i j : Fin 2, |g.inner x (gradientFun g (yt i) x) (gradientFun g (yt j) x) -
    if i = j then 1 else 0| ≤ ε

end RicciFlow.Bamler.Structure
