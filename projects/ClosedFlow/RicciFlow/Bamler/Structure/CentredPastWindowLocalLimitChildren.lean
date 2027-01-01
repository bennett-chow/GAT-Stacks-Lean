/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpaceTimeChartFamilyChildren

/-! # The child of (L): the coordinate sup bound on a past window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(lines 6454–6488) and line 7129 ("the maps `yᵢ` are locally uniformly bounded on
`P^*`-parabolic neighborhoods"). The frozen (L) `CentredPastWindowLocalLimitStatement`
(`CentredPastWindowTiedLimitChildren.lean`) is closed in `CentredPastWindowLocalLimitProof.lean`
over the one child frozen here, `CentredWindowChartCoordSupStatement`: the window-`a` form of
Lane A's proved `CentredChartFamilyCoordSupStatement` (`centredChartFamilyCoordSup`, the window
`-1`), with the window `(-1, 0)` replaced by `(a, 0)` for any `a < 0`.

No statement here takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash
transfer, `prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, `hBoot`,
`CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, or
`Thm1550Compactness/TimeInvariant/Product`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **The coordinate sup bound on the past window `(a, 0)`** (Bamler III,
`Lem_splitting_map_HE_control_beyond`, lines 6454–6488, used at line 7129). For the centred
rows, a window `a < 0` and any glued maps `Dg` of Theorem 9.31 along the whole sequence on
`(a, 0)`, on every compact `S ⊆ ℛ*` the normalized coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))_j(Tᵢ + t(x), Dg.map i x)` are eventually bounded uniformly in `i`.

*Route.* As the proved window-`-1` case `centredChartFamilyCoordSup`: `x ∈ S` has
`t(x) ∈ (a, 0)`, so the row time `zᵢ + 1/2 + t(x)` lies in `(zᵢ + 1/2 + a, zᵢ + 1/2)`, inside the
smooth heat window `[zᵢ - δᵢ⁻¹, zᵢ + 1]` once `δᵢ⁻¹ ≥ -1/2 - a`, i.e. eventually. The row
points `Dg.map i x` converge within `C` to `x` locally uniformly on `S` (Theorem 9.31(c)), so
`S` is eventually in one `P^*(pᵢ, zᵢ; r')` (the `P^*`-radius bound (α), at the earlier kernel
times the window `(a, 0)` needs); with `-A ≤ 𝒩_{pᵢ,zᵢ}(δᵢ⁻¹)` and the strong splitting, the HE
control bounds `|Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))| ≤ C(A) r'` there once `δᵢ ≤ ε̄(r')`. Size: as (a2-i),
beyond 400 lines; next split as there: (α) the uniform `P^*`-radius of `S` on `(a, 0)`,
(β) the HE control.

*Refute note.* True; the case `a = -1` is proved (`centredChartFamilyCoordSup`). Not vacuous
(flat static rows, identity maps, linear `y`). Junk: before `S ⊆ Dg.domain i` the value
`Dg.map i x` is arbitrary, but the bound is claimed only eventually. Subsequence: whole
sequence, through `Dg.point_tendsto`. Quantifiers: `Cb` depends on `j`, `S`, `a` and the data,
not on `i` or `x`. -/
def CentredWindowChartCoordSupStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    Setting (limitRowWindow (h.limitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
      (j : Fin 2) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.limitRow Y hent) φ R C M a hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S,
      |centredPoleCoords B y (fun i => (z i).time) p (φ i) j
        ((h.limitRow Y hent (φ i)).T + (x.time : ℝ)) (Dg.map i x)| ≤ Cb

end RicciFlow.Bamler.Structure
