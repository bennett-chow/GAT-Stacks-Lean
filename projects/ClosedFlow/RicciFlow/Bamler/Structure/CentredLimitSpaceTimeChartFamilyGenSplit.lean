/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieSpaceTimeSliceGenProof
import RicciFlow.Bamler.Structure.CentredChartCoordCoeffBoundJetProof
import RicciFlow.Bamler.Structure.CentredChartCoordHeatDriftProof
import RicciFlow.Analysis.Heat.DriftParabolicInteriorChildren

/-! # The space-time chart family in dimension `n`, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7125–7140 (`Lem_conv_P_star`, `Lem_splitting_map_HE_control_beyond`); Bamler II Theorem 9.31.
Target: `CentredLimitSpaceTimeChartFamilyStatementGen`
(`CentredLimitTieSpaceTimeSliceGenProof.lean`), the port of
`CentredLimitSpaceTimeChartFamilyStatement` (`CentredLimitTieSpaceTimeSliceChildren.lean:345`).
Units and pointing as there: rows `h.pastLimitRow Y hent` pointed at `(pᵢ, sᵢ + 1/2)`, row
time `sᵢ + 1/2 + t`.

## Classification of the `n = 4` tree (`centredLimitSpaceTimeChartFamily_of_jetBound`)

* (a) closer `centredLimitSpaceTimeChartFamily_of_children`
  (`CentredLimitSpaceTimeChartFamilyChildren.lean:342`, 80 lines): **ported** here.
* (a1) `centredChartFamilyCoordSmooth` (`CentredLimitSpaceTimeChartFamilyChildren.lean:264`,
  70 lines, on `CentredPastRows`): **ported and proved** here.
* (a2) closer `centredChartFamilyJetBound_of_children`
  (`CentredChartFamilyJetBoundChildren.lean:244`, 55 lines): **ported** here; its generic
  child (a2-ii) `driftParabolicJetFromSup` (any `d`) is **reused unchanged**.
* (a2-iii) closer `centredChartFamilyCoordPDE_of_children`
  (`CentredChartFamilyCoordPDEProof.lean:292`, 70 lines): **ported** here; its children
  CoeffSmooth, CoeffBound, Elliptic are stated over a bare `LimitRow` family (any `E`) and
  **reused unchanged** (`centredChartCoordCoeffSmooth`, `centredChartCoordCoeffBound`,
  `centredChartCoordElliptic`).
* (a2-iii-1) HeatDrift (`centredChartCoordHeatDrift_of_children`,
  `CentredChartCoordHeatDriftChildren.lean:295`, 120 lines, on `CentredPastRows`): **open Gen
  child** `CentredChartCoordHeatDriftStatementGen`; its three generic children (time chain rule,
  Gram time vector, moving-slice Laplacian, any `d`) are proved and reusable.
* (a2-i) CoordSup (`centredChartFamilyCoordSup`, `CentredChartFamilyCoordSupClosed.lean:42`, over
  the `P*`-radius tree `CentredChartFamilyCoordSupChildren.lean` 505 lines,
  `CentredChartFamilyPStarRadiusProof.lean` 335 lines and the pole/row kernel bound files, all on
  `CentredPastRows`): **open Gen child** `CentredChartFamilyCoordSupStatementGen`.

Port dictionary: `h.limitRow Y hent ↦ h.pastLimitRow Y hent`, `Fin 2 ↦ Fin (n - 2)`,
`c.dim = 4 ↦ c.dim = n`, `centredPoleCoords B y (fun i => (z i).time) p ↦
centredPoleCoordsGen B y s p`, `h.start_add ↦ h.pastStartAdd`, `h.inv_ge ↦ h.pastInvGe`.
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

/-! ## The statements -/

/-- **Child (a1) in dimension `n`: the pulled-back coordinates are smooth on the domains**
(port of `CentredChartFamilyCoordSmoothStatement`,
`CentredLimitSpaceTimeChartFamilyChildren.lean:175`). For the rows `pastLimitRow`, glued maps
`Dg` of Theorem 9.31 along the whole sequence on the window `(-1, 0)`, a regular chart `c` and a
window `[a, b] ⊆ interior c.times ∩ (-1, 0)`, every coordinate
`(q, t) ↦ Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_j(Tᵢ + t, Dg.map i (c(q, π t)))` is smooth on
`(c.Carrier × (a, b)) ∩ c(·, π ·)⁻¹ U_i`. Proved below (`centredChartFamilyCoordSmoothGen`). -/
def CentredChartFamilyCoordSmoothStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 → ∀ i j,
      ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : c.Carrier × ℝ => centredPoleCoordsGen B y s p (φ i) j
          ((h.pastLimitRow Y hent (φ i)).T + x.2) (Dg.map i (stChartWindowPoint c hab hsub x)))
        ((univ ×ˢ Ioo a b) ∩ stChartWindowPoint c hab hsub ⁻¹' Dg.domain i)

/-- **Child (a2) in dimension `n`: uniform jet bounds of the pulled-back coordinates** (port of
`CentredChartFamilyJetBoundStatement`, `CentredLimitSpaceTimeChartFamilyChildren.lean:228`;
Bamler III lines 7125–7140). In the setting of (a1), in every chart `ch × id` of
`c.Carrier × ℝ` and on every compact `K ⊆ ch.target × (a, b)`, each jet of
`(x₁, t) ↦ Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_j(Tᵢ + t, Dg.map i (c(ch⁻¹ x₁, π t)))` is eventually bounded
uniformly in `i`. Closed below over (a2-i) and (a2-iii)
(`centredChartFamilyJetBoundGen_of_children`). -/
def CentredChartFamilyJetBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ K : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ), IsCompact K → K ⊆ ch.target ×ˢ Ioo a b →
    ∀ r : ℕ, ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ r (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        centredPoleCoordsGen B y s p (φ i) j
          ((h.pastLimitRow Y hent (φ i)).T + x.2)
          (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x‖ ≤ Cb

/-- **Open child (a2-i) in dimension `n`: the `C⁰` bound of the normalized coordinates on
compacta of `ℛ*`** (port of `CentredChartFamilyCoordSupStatement`,
`CentredChartFamilyJetBoundChildren.lean:150`; Bamler III `Lem_splitting_map_HE_control_beyond`,
lines 6454–6488, used at line 7129). For the rows `pastLimitRow` and glued maps `Dg` along the
whole sequence on `(-1, 0)`, on every compact `S ⊆ ℛ*` the coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_j(Tᵢ + t(x), Dg.map i x)` are eventually bounded uniformly in `i`.

*`n = 4` proof.* `centredChartFamilyCoordSup` (`CentredChartFamilyCoordSupClosed.lean:42`) over
`centredChartFamilyCoordSup_of_pstarRadius` (`CentredChartFamilyCoordSupChildren.lean:485`) and
the `P*`-radius tree (`CentredChartFamilyPStarRadiusProof.lean:292`, pole and row kernel bounds):
about 900 lines plus the kernel-bound files, all on `CentredPastRows`. Port: row time
`sᵢ + 1/2 + t(x) ∈ (sᵢ - 1/2, sᵢ + 1/2)` lies in the heat window `[sᵢ - δᵢ⁻¹, sᵢ + 1]`; the
image points stay in `P*(pᵢ, sᵢ; r')` along the whole sequence (`Dg.point_tendsto`), and the HE
control with `-A ≤ 𝒩_{pᵢ,sᵢ}(δᵢ⁻¹)` (`CentredSplitRowsGen.entropy_lower`, `.split`, `.heat`)
bounds `|Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))| ≤ C(A, n) r'`.
*Paper check.* `n = 2`: `Fin 0`, no `j`, vacuously true. `n = 3`: one coordinate, same argument.
Not vacuous: static flat rows, identity maps, linear `y`. -/
def CentredChartFamilyCoordSupStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (j : Fin (n - 2)) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ i in atTop, ∀ x ∈ S,
      |centredPoleCoordsGen B y s p (φ i) j
        ((h.pastLimitRow Y hent (φ i)).T + (x.time : ℝ)) (Dg.map i x)| ≤ Cb

/-- **Open child (a2-iii-1) in dimension `n`: the drift heat equation of the chart coordinates**
(port of `CentredChartCoordHeatDriftStatement`, `CentredChartFamilyCoordPDEProof.lean:147`;
`CentredSplitRowsGen.heat`). At a point `x ∈ ch.target × (a, b)` whose chart point lies in
`U_i` and where `det Gᵢ(x) ≠ 0`, the coordinate
`f(x₁, t) = Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_j(Tᵢ + t, Dg.map i (c(ch⁻¹ x₁, π t)))` satisfies
`∂_t f = A^{kl} ∂_k ∂_l f + b^k ∂_k f` with the coefficients `ccpA`, `ccpB` (any `LimitRow`).

*`n = 4` proof.* `centredChartCoordHeatDrift_of_children`
(`CentredChartCoordHeatDriftChildren.lean:295`, 120 lines) over the proved generic children
`chartHeatTimeChain`, `gramTimeVector`, `movingSliceLaplacian`
(`CentredChartCoordHeatDriftProof.lean`) and `cchd_core` (any `d`). Port: line for line,
`h.start_add ↦ h.pastStartAdd`, `(z i).time ↦ s i`; the heat window
`[sᵢ - δᵢ⁻¹, sᵢ + 1]` and the fields `smooth`, `heat` of `CentredSplitRowsGen` have the `n = 4`
shapes, and `centredLinearAction_smooth_heat` is generic in the number of coordinates.
*Paper check.* `n = 2`: `Fin 0`, no `j`, vacuously true. `n = 3`: one coordinate. Not vacuous:
static flat rows, identity maps, linear `y` (`A = δ`, `b = 0`). -/
def CentredChartCoordHeatDriftStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ i,
    ∀ x ∈ ch.target ×ˢ Ioo a b, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i →
    (ccpMetric (h.pastLimitRow Y hent) φ Dg.map c ch i x).det ≠ 0 →
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        centredPoleCoordsGen B y s p (φ i) j
          ((h.pastLimitRow Y hent (φ i)).T + x.2)
          (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x (0, 1) =
      ∑ k, ∑ l, ccpA (h.pastLimitRow Y hent) φ Dg.map c ch i k l x *
        iteratedFDeriv ℝ 2 (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoordsGen B y s p (φ i) j
            ((h.pastLimitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          ![(EuclideanSpace.single k (1 : ℝ), 0), (EuclideanSpace.single l (1 : ℝ), 0)] +
      ∑ k, ccpB (h.pastLimitRow Y hent) φ Dg.map c ch i k x *
        fderiv ℝ (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
          centredPoleCoordsGen B y s p (φ i) j
            ((h.pastLimitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2)))) x
          (EuclideanSpace.single k (1 : ℝ), 0)

/-- **Child (a2-iii) in dimension `n`: the chart coordinates solve a drift parabolic equation**
(port of `CentredChartFamilyCoordPDEStatement`, `CentredChartFamilyJetBoundChildren.lean:203`).
Closed below over HeatDrift Gen (`centredChartFamilyCoordPDEGen_of_heatDrift`). -/
def CentredChartFamilyCoordPDEStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C → ∀ M : ℕ,
    Setting (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1))
      (limitRowWindowCorrespondence (h.pastLimitRow Y hent) φ R C M (-1)) (∅ ∩ Ioo (-1) 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1) o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.pastLimitRow Y hent) φ R M (-1)))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times),
    Icc a b ⊆ Ioo (-1) 0 →
    ∀ j, ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∃ (W : ℕ → Set (EuclideanSpace ℝ (Fin c.dim) × ℝ))
      (Ac : ℕ → Fin c.dim → Fin c.dim → EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ)
      (bc : ℕ → Fin c.dim → EuclideanSpace ℝ (Fin c.dim) × ℝ → ℝ),
      (∀ i, ∀ x ∈ W i, stChartWindowPoint c hab hsub (ch.symm x.1, x.2) ∈ Dg.domain i) ∧
      DriftParabolicFamily (ch.target ×ˢ Ioo a b) W Ac bc
        (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
          centredPoleCoordsGen B y s p (φ i) j
            ((h.pastLimitRow Y hent (φ i)).T + x.2)
            (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))

/-! ## Child (a1), proved -/

/-- **Child (a1) in dimension `n`, proved** (port of `centredChartFamilyCoordSmooth`). Near a
domain point, in the chart `c' = chartAt x.1`, the map is `lrstRead (Dg.map i) _ c c'`, smooth by
`Dg.joint_smooth`; the row coordinates are smooth at the interior row time
(`CentredSplitRowsGen.smooth`); the normalization is affine. -/
theorem centredChartFamilyCoordSmoothGen {n : ℕ} :
    CentredChartFamilyCoordSmoothStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C _ M _ hI hIn hcompat Dg c a b hab hsub hwin i j
  rintro x ⟨⟨-, hxab⟩, hxD⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) x.1 with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ x.1
  have hjs := Dg.joint_smooth c i c' hc'
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) (Ioo a b ×ˢ c'.target) :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((c'.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq.2).prodMk
        continuous_fst.continuousOn)
  have hWopen := hcont.isOpen_inter_preimage (isOpen_Ioo.prod c'.open_target) (Dg.domain_open i)
  have hWsub : (Ioo a b ×ˢ c'.target) ∩ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) ⁻¹' Dg.domain i ⊆
      lrstChartRegion₀ c c' (Dg.domain i) := by
    rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    refine ⟨hsub (Ioo_subset_Icc_self hq1), hq2, fun hq => ?_⟩
    have hτ : stChartWindowTime c hab hsub q.1 = ⟨q.1, hq⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hq1))
    change c.toSpaceTime (c'.symm q.2, stChartWindowTime c hab hsub q.1) ∈ Dg.domain i at hq3
    rwa [hτ] at hq3
  have hq₀ : (x.2, c' x.1) ∈ (Ioo a b ×ˢ c'.target) ∩
      (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        stChartWindowPoint c hab hsub (c'.symm q.2, q.1)) ⁻¹' Dg.domain i := by
    refine ⟨⟨hxab, mem_chart_target _ _⟩, ?_⟩
    change stChartWindowPoint c hab hsub (c'.symm (c' x.1), x.2) ∈ Dg.domain i
    rw [c'.left_inv (mem_chart_source _ x.1)]
    exact hxD
  have hread := (hjs.mono hWsub).contMDiffAt (hWopen.mem_nhds hq₀)
  have hc's : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ c' x.1 :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
      (mem_chart_source _ x.1)
  have hψ : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
      (fun y' : c.Carrier × ℝ => (y'.2, c' y'.1)) x :=
    contMDiffAt_snd.prodMk_space (hc's.comp x contMDiffAt_fst)
  have hΦ : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun y' : c.Carrier × ℝ => Dg.map i (stChartWindowPoint c hab hsub y')) x := by
    refine (hread.comp x hψ).congr_of_eventuallyEq ?_
    filter_upwards [(c'.open_source.prod isOpen_Ioo).mem_nhds
      (show x ∈ c'.source ×ˢ Ioo a b from ⟨mem_chart_source _ x.1, hxab⟩)] with y' hy'
    have hyt : y'.2 ∈ c.times := interior_subset (hsub (Ioo_subset_Icc_self hy'.2))
    have hτ : stChartWindowTime c hab hsub y'.2 = ⟨y'.2, hyt⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self hy'.2))
    simp only [Function.comp_apply, lrstRead, lrstSliceRead, hyt, ↓reduceDIte,
      c'.left_inv hy'.1, stChartWindowPoint, hτ]
  have hxw := hwin (Ioo_subset_Icc_self hxab)
  have hst := h.pastStartAdd (φ i)
  have hyl : ∀ l, ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun y' : c.Carrier × ℝ => y (φ i) l (s (φ i) + 1 / 2 + y'.2)
        (Dg.map i (stChartWindowPoint c hab hsub y'))) x := by
    intro l
    have hmem : Icc (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1) ×ˢ
        (univ : Set (X (φ i)).data.M) ∈
        𝓝 (s (φ i) + 1 / 2 + x.2, Dg.map i (stChartWindowPoint c hab hsub x)) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [hxw.1]) (by linarith [hxw.2])) univ_mem
    have hy0 := (h.smooth (φ i) l).contMDiffAt hmem
    have htime : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y' : c.Carrier × ℝ => s (φ i) + 1 / 2 + y'.2) x :=
      ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt).comp x contMDiffAt_snd
    exact hy0.comp x (htime.prodMk hΦ)
  have hv : ContMDiffAt ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (n - 2) → ℝ) ∞
      (fun y' : c.Carrier × ℝ => fun l => y (φ i) l (s (φ i) + 1 / 2 + y'.2)
        (Dg.map i (stChartWindowPoint c hab hsub y'))) x :=
    contMDiffAt_pi_space.2 hyl
  have hlin : ContDiff ℝ ∞ (fun v : Fin (n - 2) → ℝ =>
      ∑ l, B (φ i) j l * (v l - y (φ i) l (s (φ i)) (p (φ i)))) :=
    ContDiff.sum fun l _ => contDiff_const.mul ((contDiff_apply ℝ ℝ l).sub contDiff_const)
  exact hlin.contMDiff.contMDiffAt.comp x hv

/-! ## The closers -/

/-- **Child (a2-iii) in dimension `n` over HeatDrift Gen** (port of
`centredChartFamilyCoordPDE_of_children`, `CentredChartFamilyCoordPDEProof.lean:292`; the
bare-`LimitRow` children CoeffSmooth, CoeffBound, Elliptic are the proved `n = 4` ones). -/
theorem centredChartFamilyCoordPDEGen_of_heatDrift {n : ℕ}
    (heqn : CentredChartCoordHeatDriftStatementGen.{u} E n) :
    CentredChartFamilyCoordPDEStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim M hS hI hIn hcompat Dg c a b hab
    hsub hwin j ch hch
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hsm' := centredChartCoordCoeffSmooth Y (h.pastLimitRow Y hent) htol φ R C hlim M hS hI
    hIn hcompat Dg c a b hab hsub hwin ch hch
  have hbd' := centredChartCoordCoeffBound Y (h.pastLimitRow Y hent) htol φ R C hlim M hS hI hIn
    hcompat Dg c a b hab hsub hwin ch hch
  have hell' := centredChartCoordElliptic Y (h.pastLimitRow Y hent) htol φ R C hlim M hS hI hIn
    hcompat Dg c a b hab hsub hwin ch hch
  set U : Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := ch.target ×ˢ Ioo a b
  set P : EuclideanSpace ℝ (Fin c.dim) × ℝ → R.flow.SpaceTime :=
    fun x => stChartWindowPoint c hab hsub (ch.symm x.1, x.2)
  have hUo : IsOpen U := ch.open_target.prod isOpen_Ioo
  have hPc : ContinuousOn P U :=
    (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
      ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
        continuous_snd.continuousOn)
  have hPstar : ∀ x ∈ U,
      P x ∈ limitRowStar (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat := by
    intro x _
    have ht := (projIcc a b hab x.2).2
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  let W : ℕ → Set (EuclideanSpace ℝ (Fin c.dim) × ℝ) := fun i =>
    (U ∩ P ⁻¹' Dg.domain i) ∩
      interior {x | (ccpMetric (h.pastLimitRow Y hent) φ Dg.map c ch i x).det ≠ 0}
  have hWdet : ∀ i, ∀ x ∈ W i, (ccpMetric (h.pastLimitRow Y hent) φ Dg.map c ch i x).det ≠ 0 :=
    fun i x hx => interior_subset hx.2
  refine ⟨W, ccpA (h.pastLimitRow Y hent) φ Dg.map c ch,
    ccpB (h.pastLimitRow Y hent) φ Dg.map c ch, fun i x hx => hx.1.2, ?_⟩
  refine
    { isOpen := fun i => (hPc.isOpen_inter_preimage hUo (Dg.domain_open i)).inter isOpen_interior
      subset := fun i x hx => hx.1.1
      exhausts := ?_
      smooth_A := fun i k l x hx =>
        ((hsm' i x hx.1.1 hx.1.2 (hWdet i x hx)).1 k l).contDiffWithinAt
      smooth_b := fun i k x hx =>
        ((hsm' i x hx.1.1 hx.1.2 (hWdet i x hx)).2 k).contDiffWithinAt
      eqn := fun i x hx => heqn hdim hn A X y s p B δ D h Y hent φ R C hlim M hS hI hIn
        hcompat Dg c a b hab hsub hwin j ch hch i x hx.1.1 hx.1.2 (hWdet i x hx)
      bound := fun K hK hKU r => hbd' K hK hKU r
      elliptic := fun K hK hKU => hell' K hK hKU }
  -- the exhaustion
  intro K hK hKU
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hUo hKU
  have hSs : P '' K' ⊆ limitRowStar (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPstar x (hK'U hx)
  obtain ⟨lam, hlam, hev⟩ := hell' K' hK' hK'U
  filter_upwards [Dg.exhausts _ (hK'.image_of_continuousOn (hPc.mono hK'U)) hSs, hev]
    with i hi hel
  intro x hx
  have hxK' := interior_subset (hKK' hx)
  refine ⟨⟨hK'U hxK', hi (mem_image_of_mem _ hxK')⟩, interior_mono ?_ (hKK' hx)⟩
  intro x' hx'
  exact det_ne_zero_of_inv_elliptic hlam (hel x' hx')

/-- **Child (a2) in dimension `n` over (a2-i) and (a2-iii)** (port of
`centredChartFamilyJetBound_of_children`, `CentredChartFamilyJetBoundChildren.lean:244`; the
generic (a2-ii) is `driftParabolicJetFromSup`, any `d`). -/
theorem centredChartFamilyJetBoundGen_of_children {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n)
    (hpde : CentredChartFamilyCoordPDEStatementGen.{u} E n) :
    CentredChartFamilyJetBoundStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim M hS hI hIn hcompat Dg c a b hab
    hsub hwin j ch hch K hK hKsub r
  obtain ⟨W, Ac, bc, hWdom, hP⟩ := hpde hdim hn A X y s p B δ D h Y hent φ R C hlim M hS
    hI hIn hcompat Dg c a b hab hsub hwin j ch hch
  refine RicciFlow.Analysis.Heat.DriftParabolic.driftParabolicJetFromSup c.dim
    (ch.target ×ˢ Ioo a b) W Ac bc
    (fun i (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
      centredPoleCoordsGen B y s p (φ i) j
        ((h.pastLimitRow Y hent (φ i)).T + x.2)
        (Dg.map i (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
    (ch.open_target.prod isOpen_Ioo) hP ?_ ?_ K hK hKsub r
  · -- smoothness on `W i`, from child (a1)
    intro i
    have hF := (centredChartFamilyCoordSmoothGen (E := E)) hdim hn A X y s p B δ D h Y hent
      φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin i j
    have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ ch.symm ch.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hch)
    have hmap : ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ => (ch.symm x.1, x.2)) (W i) :=
      (hsymm.comp contMDiffOn_fst fun x hx => (hP.subset i hx).1).prodMk contMDiffOn_snd
    have h2 := hF.comp hmap fun x hx => ⟨⟨mem_univ _, (hP.subset i hx).2⟩, hWdom i x hx⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  · -- the `C⁰` bound, from child (a2-i)
    intro K' hK' hK'U
    have htol := h.pastLimitRow_tolerance_tendsto Y hent
    have hgc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        stChartWindowPoint c hab hsub (ch.symm x.1, x.2)) (ch.target ×ˢ Ioo a b) :=
      (continuous_stChartWindowPoint c hab hsub).comp_continuousOn
        ((ch.continuousOn_symm.comp continuous_fst.continuousOn fun x hx => hx.1).prodMk
          continuous_snd.continuousOn)
    have hSs : (fun x : EuclideanSpace ℝ (Fin c.dim) × ℝ =>
        stChartWindowPoint c hab hsub (ch.symm x.1, x.2)) '' K' ⊆
        limitRowStar (h.pastLimitRow Y hent) φ R C M (-1) hI hIn hcompat := by
      rintro _ ⟨x, -, rfl⟩
      have ht := (projIcc a b hab x.2).2
      exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
        (c.isRegularPoint (ch.symm x.1, stChartWindowTime c hab hsub x.2)
          (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
    obtain ⟨Cb, hCb⟩ := hsup hdim hn A X y s p B δ D h Y hent φ R C hlim M hS hI hIn
      hcompat Dg j _ (hK'.image_of_continuousOn (hgc.mono hK'U)) hSs
    refine ⟨Cb, hCb.mono fun i hi x hx => ?_⟩
    have htime : ((stChartWindowPoint c hab hsub (ch.symm x.1, x.2)).time : ℝ) = x.2 :=
      stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self (hK'U hx).2)
    have hb := hi _ ⟨x, hx, rfl⟩
    rw [htime] at hb
    exact hb

/-- **The chart family in dimension `n` over the jet bound** (port of
`centredLimitSpaceTimeChartFamily_of_children`,
`CentredLimitSpaceTimeChartFamilyChildren.lean:342`, with (a1) the proved
`centredChartFamilyCoordSmoothGen`). One family of glued maps `Dg` along the whole sequence on
the window `(-1, 0)`; the window `[-1/2 - ε, -1/2 + ε]`, `ε ≤ 1/4`, inside `interior c.times`;
`F.map i (q, t) = Dg.map i (c(q, π t))`; slices from `stSliceOfMaps`; the reach from
`Dg.point_tendsto` at time `-1/2`. -/
theorem centredLimitSpaceTimeChartFamilyGen_of_jetBound {n : ℕ}
    (hjet : CentredChartFamilyJetBoundStatementGen.{u} E n) :
    CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ _ _ _ _ _ _ κ' hκ' c hc hci _
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N
        hlt hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  -- the window `[-1/2 - ε, -1/2 + ε]`
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hci
  have hε : 0 < min (ρ / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
  have hε1 : min (ρ / 2) (1 / 4 : ℝ) ≤ ρ / 2 := min_le_left _ _
  have hε2 : min (ρ / 2) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  generalize min (ρ / 2) (1 / 4 : ℝ) = ε at hε hε1 hε2
  have hab : (-1 / 2 - ε : ℝ) ≤ -1 / 2 + ε := by linarith
  have hsub : Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ interior c.times := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hwin : Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ Ioo (-1 : ℝ) 0 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstar : ∀ (q : c.Carrier) (t : c.times), (t : ℝ) ∈ Icc (-1 / 2 - ε) (-1 / 2 + ε) →
      c.toSpaceTime (q, t) ∈ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun q t ht => mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn
      hcompat (c.isRegularPoint (q, t)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hsub ht)))) (hwin ht)
  have hGstar : ∀ x : c.Carrier × ℝ, stChartWindowPoint c hab hsub x ∈
      limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat :=
    fun x => hstar x.1 _ (projIcc _ _ hab x.2).2
  have hGc := continuous_stChartWindowPoint c hab hsub
  refine ⟨ε, hε, hsub.trans interior_subset,
    { domain := fun i => (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε)) ∩
        stChartWindowPoint c hab hsub ⁻¹' Dg.domain i
      domain_open := fun i => (isOpen_univ.prod isOpen_Ioo).inter
        ((Dg.domain_open i).preimage hGc)
      exhausts := fun K hK hKw => by
        have hKs : stChartWindowPoint c hab hsub '' K ⊆
            limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
          rintro _ ⟨x, -, rfl⟩
          exact hGstar x
        filter_upwards [Dg.exhausts _ (hK.image hGc) hKs] with i hi
        exact fun x hx => ⟨hKw hx, hi (mem_image_of_mem _ hx)⟩
      map := fun i x => Dg.map i (stChartWindowPoint c hab hsub x)
      slice := fun t ht => stSliceOfMaps Dg.toLimitRowSpacetimeMapsAlong' c t
        (stChartWindowTime c hab hsub t)
        (stChartWindowTime_coe_of_mem c hab hsub (Ioo_subset_Icc_self ht))
        (fun q => hstar q _ (projIcc _ _ hab t).2)
      slice_chart := fun _ _ _ _ => rfl
      coord_smooth := centredChartFamilyCoordSmoothGen hdim hn A X y s p B δ D h Y hent φ R C
        hlim N hS hI hIn hcompat Dg c _ _ hab hsub hwin
      coord_bounded := hjet hdim hn A X y s p B δ D h Y hent φ R C hlim N hS hI hIn
        hcompat Dg c _ _ hab hsub hwin }, fun q' => ?_⟩
  -- the reach at `-1/2` along `κ ∘ κ'`
  have hm : (-1 / 2 : ℝ) ∈ Icc (-1 / 2 - ε) (-1 / 2 + ε) := ⟨by linarith, by linarith⟩
  have hτ : stChartWindowTime c hab hsub (-1 / 2) = ⟨-1 / 2, hc⟩ :=
    Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hm)
  have hx := hstar q' ⟨-1 / 2, hc⟩ hm
  have hpt := Dg.point_tendsto _ hx (fun _ => -1 / 2) tendsto_const_nhds fun k => by
    refine ⟨?_, by norm_num⟩
    rw [h.pastLimitRow_shiftStart]
    have := h.pastInvGe (φ (id k))
    linarith
  have h2 := hpt.comp' (hκ.comp hκ')
  change CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
    (fun n => Dg.map ((κ ∘ κ') n) (c.toSpaceTime (q', stChartWindowTime c hab hsub (-1 / 2))))
    (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))
  rw [hτ]
  exact h2

/-- **The chart family in dimension `n` over its two open children** (a2-i) CoordSup Gen and
(a2-iii-1) HeatDrift Gen. -/
theorem centredLimitSpaceTimeChartFamilyGen_of_children {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n)
    (heqn : CentredChartCoordHeatDriftStatementGen.{u} E n) :
    CentredLimitSpaceTimeChartFamilyStatementGen.{u} E n :=
  centredLimitSpaceTimeChartFamilyGen_of_jetBound
    (centredChartFamilyJetBoundGen_of_children hsup
      (centredChartFamilyCoordPDEGen_of_heatDrift heqn))

/-- **The space-time slice child in dimension `n` over the two open children.** -/
theorem centredLimitTieSpaceTimeSliceGen_of_children {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n)
    (heqn : CentredChartCoordHeatDriftStatementGen.{u} E n) :
    CentredLimitTieSpaceTimeSliceStatementGen.{u} E n :=
  centredLimitTieSpaceTimeSliceGen_of_chartFamily
    (centredLimitSpaceTimeChartFamilyGen_of_children hsup heqn)

/-- **Child (a1-S) in dimension `n` over the two open children.** -/
theorem centredLimitSplitSmoothGen_of_children {n : ℕ}
    (hsup : CentredChartFamilyCoordSupStatementGen.{u} E n)
    (heqn : CentredChartCoordHeatDriftStatementGen.{u} E n) :
    CentredLimitSplitSmoothStatementGen.{u} E n :=
  centredLimitSplitSmoothGen_of_chartFamily
    (centredLimitSpaceTimeChartFamilyGen_of_children hsup heqn)

end RicciFlow.Bamler.Structure
