/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.SelectedIntrinsicChartCover
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpoint
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Bamler.Entropy.Nash

/-! # Statement: uniform slice charts on a selected fiber

Statement only. Bamler III (arXiv:2009.03243v2), Lemma
`Lem_almost_eucl_slice_loc`, in the chart form used by the intrinsic
oscillation bound. At a point `q` of a selected regular two-scalar fiber at
time `t`, with scale `s` at most the curvature radius at `(q, t)`, pointed Nash
entropy at least `-A` at age `η⁻¹ s²`, and a matrix `B` for which the centered
coordinates `B (y - y(q, t))` are strongly `η`-split at `(q, t)` and scale `s`,
the fiber has the chart cover of `IntrinsicChartCover` at `q` and scale `s`.
The hop constant `a` and the metric constants `P, Q` depend only on `A`. The
original Gram bound is `2 / det B`. The coordinates are caloric past `t`
because the original unit strong map on the row covers `[t - η⁻¹ s², t + s²]`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Uniform slice charts on selected fibers, with constants before the row. -/
def SelectedFiberSliceChartStatement : Prop :=
  ∀ A : ℝ, ∃ a P Q : ℝ, a ∈ Ioc (0 : ℝ) (1 / 20) ∧ 0 ≤ P ∧ 0 < Q ∧
  ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  Module.finrank ℝ E = 4 →
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ) (w : ℝ → X.data.M → ℝ≥0∞) (L : ℝ≥0∞),
  X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ z : RegularTimeTwoScalarFiber (n := 2)
      (fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e) (y 0) (y 1) w 0 L,
  ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
    (η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
  η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
  X.kernelStart ≤ splittingStart z.time η s →
  splittingStart 0 δ 1 ≤ splittingStart z.time η s →
  z.time + s ^ 2 ≤ splittingEnd 0 δ 1 →
  ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q.1.1 z.time →
  -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time η s)
    z.time q.1.1 →
  0 < B.det →
  IsStrongSplittingMap X.data.S.base.metric X.kernel z.time η s q.1.1
    (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
  z.IntrinsicChartCover q a s P Q (2 / B.det)

end RicciFlow.Bamler.Structure
