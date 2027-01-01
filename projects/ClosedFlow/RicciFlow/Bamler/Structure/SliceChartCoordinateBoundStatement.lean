/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SelectedFiberSliceChartStatement

/-! # Statement: the transformed coordinates are bounded near the pole

Statement only. Bamler III (arXiv:2009.03243v2), Lemma
`Lem_splitting_map_HE_control_beyond`, combined with the inclusion of the
two-sided parabolic neighborhood in `P*` under a curvature-radius bound, in the
scale-free form used by the slice-chart compactness argument (child C1 of
`SelectedFiberSliceChartStatement`). At a pole `(q, t)` of an actual closed row
with `s` at most the curvature radius, pointed Nash entropy at least `-A` at age
`η⁻¹ s²` and `B (y - y(q, t))` strongly `η`-split at `(q, t)` and scale `s`, the
transformed coordinates are at most `C s` on the time-`t` ball of radius
`3s/10` for times within `h₀ s²` of `t`. The constants `C, h₀, η₁` depend
only on `A`.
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

/-- Scale-free bound for strongly split transformed coordinates on a
neighborhood of the pole, with constants before the row. -/
def SliceChartCoordinateBoundStatement : Prop :=
  ∀ A : ℝ, ∃ C h₀ η₁ : ℝ, 0 < C ∧ h₀ ∈ Ioc (0 : ℝ) 1 ∧ 0 < η₁ ∧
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
  ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - h₀ * s ^ 2) (t + h₀ * s ^ 2) →
    riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (3 / 10 * s) →
    |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C * s

end RicciFlow.Bamler.Structure
