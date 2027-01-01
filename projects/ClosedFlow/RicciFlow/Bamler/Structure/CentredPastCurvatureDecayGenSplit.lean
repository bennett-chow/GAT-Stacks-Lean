/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.CentredPastFlatUnderFloorProof
import RicciFlow.Bamler.Structure.RowBackwardShiBoundProof
import RicciFlow.Bamler.Structure.RowCurvatureInterpolationProved
import RicciFlow.Bamler.Structure.RowBackwardBallInPastBallProof
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof
import RicciFlow.Bamler.Structure.TwoSplitRicciFlatFlatnessProof
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof
import RicciFlow.Bamler.Structure.Prop161Proved

/-! # Past curvature decay in dimension `n`, split at the `n = 4` adapter

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7144). Target: `CentredPastCurvatureDecayStatementGen E n` (child 1 of
`CentredPastFlatChartsGenSplit.lean`, job J47), closed here by
`centredPastCurvatureDecayGen_of_children` over six dimension-`n` children. Units as at
`n = 4`: `r = 1` in the rows, row window `[sᵢ - 1/8, sᵢ - 1/16]` = paper `[-5/4, -9/8]`.

## The `n = 4` proof DAG (HEAD of 2026-12-09)

`CentredPastCurvatureDecayStatement` ⇐ floor + under-floor (`CentredPastCurvatureDecayProof`);
under-floor ⇐ small curvature + `rowBackwardShiBound` + `rowCurvatureInterpolation`
(`CentredPastFlatUnderFloorClosed`); small curvature ⇐ enlarged floor + enlarged flatness +
`rowBackwardBallInPastBall` (`CentredPastFlatLimitCoreChildren`); the enlarged floor and the
enlarged flatness both come from one core, `centredLimit_subseq_of_children`
(`CentredPastFlatLimitAdapterChildren.lean:664`): every subsequence has a further one with a
floor and `|Rm| → 0` on the past balls. The core reads nine adapter children; at HEAD
(`CentredSplitStaticEntropyLimitCurrentLeavesV3.lean`, `Prop171FourFrontierV13.lean`) all are
proved except `hprod` inside child 7.

## What is ported here

The decay is proved directly from the core (the floor half of the `n = 4` decay is not needed:
the `n = 4` under-floor assembly ignores its floor). The row adapter
(`CentredPastRows.limitRow`) is ported to `CentredSplitRowsGen` (`pastLimitRow`; it reads only
`s i`, never the fiber). Dimension-free proved pieces are reused as they are:
`limitRowSubseqSlabLimit` (adapter 2), `twoSplitRicciFlatFlatness` (adapter 6, any `d = k + 2`),
`limitRowWorldlineTransport_of_children limitRowImageWorldlineClose` (adapter 8),
`epsRegCodimTwoDomain` (Prop 16.1), `rowBackwardBallInPastBall`, `rowBackwardShiBound`,
`rowCurvatureInterpolation`.

## The dimension-`n` children

1. `CentredPoleForwardEntropyStatementGen` (adapter 1; `n = 4`: proved);
2. `CentredLimitCentreClaimStatementGen` (adapter 3; `n = 4`: proved);
3. `CentredLimitPastSplittingStatementGen` (adapter 4; `n = 4`: proved);
4. `CentredLimitPastRicciFlatStatementGen` (adapter 5; `n = 4`: proved);
5. `CentredLimitFlatComponentStatementGen` (adapter 7; `n = 4`: 7a proved, 7b `hprod` OPEN);
6. `CentredLimitBallCaptureStatementGen` (adapter 9; `n = 4`: proved).

Each is the `n = 4` statement with `Fin 4 ↦ Fin n`, `Fin 2 ↦ Fin (n - 2)`, chart dimension
`4 ↦ n`, and the `n = 4` row bundle (`e`, `w`, `T₀`, `L`, `z`) replaced by
`CentredSplitRowsGen n (fiberFloorGen (n - 2))` with row times `s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The rows as limit rows pointed at `(pᵢ, sᵢ + 1/2)` (port of `CentredPastRows.limitRow`) -/

namespace CentredSplitRowsGen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

theorem pastInvGe (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    100 ≤ (δ i)⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) (h.tol_pos i)]
  linarith [h.tol_le i]

theorem pastStartAdd (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    splittingStart (s i) (δ i) 1 + 100 ≤ s i := by
  have := h.pastInvGe i
  simp only [splittingStart, one_pow, mul_one]
  linarith

theorem pastStartLt (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    splittingStart (s i) (δ i) 1 < s i + 1 / 2 := by
  linarith [h.pastStartAdd i]

theorem pastSlab (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    Icc (splittingStart (s i) (δ i) 1) (s i + 1 / 2) ⊆ (X i).domain.regular :=
  (Icc_subset_Icc le_rfl (by linarith)).trans (h.regular i)

variable [NeZero (Module.finrank ℝ E)]

/-- The row with its genuine kernel on the regular slab `[sᵢ - δᵢ⁻¹, sᵢ + 1/2]`, pole time
`sᵢ + 1/2` (dimension-`n` form of `CentredPastRows.poleSource`). -/
def pastPoleSource (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    ClosedUnitRicciSource.{u} E :=
  (X i).atRegularPole (splittingStart (s i) (δ i) 1) (s i + 1 / 2) (h.pastStartLt i)
    (h.pastSlab i)

theorem pastPoleSource_slab (h : CentredSplitRowsGen n Φ A X y s p B δ D) (i : ℕ) :
    (h.pastPoleSource i).HasRegularKernelSlab :=
  ⟨h.pastStartLt i, h.pastSlab i⟩

/-- The entropy bound `𝒩_{pᵢ, sᵢ + 1/2}(1) ≥ -Y` at the forward pole. -/
abbrev PastPoleEntropy (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) : Prop :=
  ∀ i, -Y ≤ pointedNashEntropy (X i).data.S.base.metric (h.pastPoleSource i).kernel
    (s i + 1 / 2 - 1) (s i + 1 / 2) (p i)

/-- **The rows as limit rows pointed at `(pᵢ, sᵢ + 1/2)`** (paper time `0`, line 7107), on
`[sᵢ - δᵢ⁻¹, sᵢ + 1/2]`, tolerance `(1/2 + δᵢ⁻¹)⁻¹`; the port of `CentredPastRows.limitRow`. -/
@[reducible] def pastLimitRow (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) : LimitRow.{u} E Y where
  M := (X i).data.M
  D := RealTimeInterval.closed (splittingStart (s i) (δ i) 1) (s i + 1 / 2)
    (h.pastStartLt i).le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (h.pastPoleSource i).isRicciFlowOn_kernelSlab (h.pastPoleSource_slab i)
  K := (h.pastPoleSource i).kernel
  kernel := (h.pastPoleSource i).isEvolvingHeatKernelOn_kernelSlab (h.pastPoleSource_slab i)
  p := p i
  T := s i + 1 / 2
  tolerance := (s i + 1 / 2 - splittingStart (s i) (δ i) 1)⁻¹
  tolerance_mem := by
    have h1 := h.pastStartAdd i
    exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  window := by
    have hw : splittingStart (s i + 1 / 2)
        (s i + 1 / 2 - splittingStart (s i) (δ i) 1)⁻¹ 1 =
        splittingStart (s i) (δ i) 1 := by
      simp only [splittingStart, inv_inv, one_pow, mul_one]
      ring
    rw [hw]
    exact subset_rfl
  entropy := hent i

theorem pastLimitRow_tolerance (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    (h.pastLimitRow Y hent i).tolerance = (1 / 2 + (δ i)⁻¹)⁻¹ := by
  change (s i + 1 / 2 - splittingStart (s i) (δ i) 1)⁻¹ = _
  simp only [splittingStart, one_pow, mul_one]
  congr 1
  ring

theorem pastLimitRow_tolerance_tendsto (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) :
    Tendsto (fun i => (h.pastLimitRow Y hent i).tolerance) atTop (𝓝 0) := by
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
  have h2 : Tendsto (fun i => 1 / 2 + (δ i)⁻¹) atTop atTop :=
    tendsto_atTop_add_const_left _ _ hpos.inv_tendsto_nhdsGT_zero
  exact (tendsto_inv_atTop_zero.comp h2).congr fun i =>
    (h.pastLimitRow_tolerance Y hent i).symm

theorem pastLimitRow_shiftStart (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (i : ℕ) :
    (h.pastLimitRow Y hent i).shiftStart = -(1 / 2 + (δ i)⁻¹) := by
  change splittingStart 0 (s i + 1 / 2 - splittingStart (s i) (δ i) 1)⁻¹ 1 = _
  simp only [splittingStart, inv_inv, one_pow, mul_one]
  ring

end CentredSplitRowsGen

/-! ## The children -/

/-- **Child 1 (Gen): the entropy bound at the forward pole `(p, T + 1/2)`** (Bamler III line
7102; Bamler I Corollary 5.11, Proposition 9.5). Port of `CentredPoleForwardEntropyStatement`,
**proved at `n = 4`** (`centredPoleForwardEntropy`, `CentredPoleForwardEntropyProof.lean`,
174 lines). The `n = 4` premise `finrank E = 4` is dropped: `C₀` depends on `E` only.

*Why true.* `𝒩_{p,T}(1/2) ≥ 𝒩_{p,T}(T - s) ≥ -A` (monotone in the scale); Corollary 5.11 at
reference time `T - 1/2`, slice `T`, `R ≥ -n/(2(t - s))`, gives
`𝒩_{p,T+1/2}(1) ≥ 𝒩_{p,T}(1/2) - c(n) d_{W₁} - (n/2) log 2`, and `r_Rm(p, T) ≥ 1` with
Proposition 9.5 bounds the `W₁` term. Only the constants depend on `n = finrank E`.

*Edge cases (paper check).* `n = 2`, `n = 3`: the same three steps with `c(n)`; nothing uses
the splitting. *Size.* Port of the 174-line `n = 4` file (constants `4 ↦ finrank E`). -/
def CentredPoleForwardEntropyStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ C₀ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (s T A : ℝ) (hsT : s < T + 1 / 2)
      (hJ : Icc s (T + 1 / 2) ⊆ X.domain.regular),
    X.kernelStart ≤ s → s + 100 ≤ T → Icc s (T + 100) ⊆ X.domain.regular →
    T + 100 ≤ X.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel s T p →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S p T →
    -(A + C₀) ≤ pointedNashEntropy X.data.S.base.metric
      (X.atRegularPole s (T + 1 / 2) hsT hJ).kernel (T + 1 / 2 - 1) (T + 1 / 2) p

/-- **Child 2 (Gen): the Claim** (Bamler III lines 7110–7121). Port of
`CentredLimitCentreClaimStatement`, **proved at `n = 4`** (`centredLimitCentreClaim_of_children`,
`CentredLimitCentreClaimProof.lean:149`, over `centredLimitCentreSubconverge`, 201-line file,
and `centredLimitCentreChart`). Along every `𝔽`-limit of the rows, after a further
subsequence, the centres `(pᵢ, sᵢ)` (shifted time `-1/2`) converge within `C` to a point of a
regular chart of dimension `n` whose times contain `(-3/2, 0)`.

*Why true.* `r_Rm(pᵢ, sᵢ) ≥ 1` and Bamler I Proposition 9.5 put the `H_n`-centres near `pᵢ`;
Bamler II (`SYNConvParabNbhd`) makes a two-sided parabolic neighbourhood unscathed, which is a
regular chart; its dimension is `finrank E = n` (`limitRowStarDim`).

*Edge cases (paper check).* `n = 2`, `n = 3`: the argument never reads the splitting maps; the
chart is `2`- resp. `3`-dimensional. *Size.* Port of ~400 lines (`n = 4` files above plus
the chart closer). -/
def CentredLimitCentreClaimStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
        (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩))

/-- **Child 3 (Gen): the splitting maps converge on `ℛ_{(-∞,-1)}`** (Bamler III lines
7125–7131, `Lem_conv_P_star`, `Thm_limit_from_strong_splitting`). Port of
`CentredLimitPastSplittingStatement`, **proved at `n = 4`**
(`centredLimitPastSplitting_of_kernelFloor` over `centredBaseKernelFloor` and the proved slice
engine `limitRowSliceEngine`). On every `n`-dimensional regular chart, at every time before
shifted `-1/2`, there are `n - 2` smooth limit coordinates with orthonormal gradients and zero
Hessian.

*Why true.* The `n - 2` splitting maps of the rows have `δᵢ → 0` strong-splitting defect;
they converge on `ℛ` (`C^∞` on compacta), and the limits have `⟨∇yₐ, ∇y_b⟩ = δₐ_b`,
`∇²yₐ = 0` by the vanishing of the defect integrals (`Thm_limit_from_strong_splitting`).

*Edge cases (paper check).* `n = 2` (`k = 0`): `Fin 0`, the conclusion is trivially true.
`n = 3` (`k = 1`): one parallel coordinate. *Size.* Port of the `n = 4` engine route
(`LimitRowSliceEngineProved`, `CentredBaseKernelFloor*`; ~500 lines, check `Fin 2` uses). -/
def CentredLimitPastSplittingStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (c : R.flow.RegularChart) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))]
      (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∃ yinf : Fin (n - 2) → c.Carrier → ℝ, (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
        (∀ a b q, (c.metric t).inner q (gradientFun (c.metric t) (yinf a) q)
          (gradientFun (c.metric t) (yinf b) q) = if a = b then 1 else 0) ∧
        (∀ a q, hessTensorAt (c.metric t) (yinf a) q = 0)

/-- **Child 4 (Gen): `Ric ≡ 0` on `ℛ_{(-∞,-1)}`** (Bamler III line 7136,
`Thm_limit_from_static`, with `WA(2)`). Port of `CentredLimitPastRicciFlatStatement`,
**proved at `n = 4`** (`centredLimitPastRicciFlat_of_children_closed`,
`CentredLimitFlatComponentChildren.lean:474`, over `centredBaseEntropy`,
`centredBaseRowStatic` and `centredLimitBaseChangeRicci`).

*Why true.* The rows are scale-normalized almost static with `δᵢ → 0`; after the base change
to the limit, the static defect vanishes on `ℛ`, so `Ric = 0` on every regular chart before
shifted time `-1/2` (paper time `-1`).

*Edge cases (paper check).* `n = 2`, `n = 3`: the static argument is dimension-free (it reads
`R`, `Ric` and the kernel only). *Size.* Port of ~300 lines (base entropy 69, row static 79,
base change 51, closer). -/
def CentredLimitPastRicciFlatStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
      ∀ q, metricRicciAt (c.metric t) q = 0

/-- **Child 5 (Gen): the complete flat component through the centre's worldline** (Bamler III
lines 7136–7144). Port of `CentredLimitFlatComponentStatement` (adapter child 7), **open at
`n = 4`**: `centredLimitFlatComponent_of_children` (`CentredLimitFlatComponentChildren.lean:488`)
over 7a `CentredLimitFiberSurvivalStatement` (proved) and 7b `hprod`
`CentredLimitFlatProductComponentStatement` (open; frontier in `the project notes`:
17 leaves, all through Thm 15.50 / the spacetime splitting node). Given `Rm ≡ 0` on the
`n`-dimensional charts before `-1/2` and the Claim's chart `c₀`, there is an `n`-dimensional
chart `c` through the worldline of the centre at shifted time `-5/8`, static on
`(-3/4, -1/2)`, whose slices have compact closed balls.

*Why true.* The fiber floor (`fiberFloorGen`, `Dᵢ → ∞`) passes to the limit: the `2`-dimensional
fiber `Σ⁰∞` through `x∞` is complete and survives over `(-3/2, -1/2)` (lines 7137–7140; 7a).
With the splitting `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}` (lines 7130–7132) and `Rm ≡ 0`, the component of
`ℛ_{(-3/2,-1)}` through `x∞` is the constant flow on a complete flat `ℝⁿ/Γ`, `Γ` acting on
`ℝ^{n-2}` by translations (lines 7141–7144; 7b). Complete ⇒ closed balls compact.

*Edge cases (paper check).* `n = 2` (`k = 0`): no splitting; the fiber is the whole slice, the
floor makes the component of `x∞` a complete flat surface, static by `Ric ≡ 0`. `n = 3`
(`k = 1`): `ℝ × Σ²`, `Σ` the complete flat fiber, `Γ` acting by translations along `ℝ`.
*Size.* The `n = 4` 7a tree is proved (several hundred lines); `hprod` is open at `n = 4` and
its Gen form inherits the 17 S1 leaves; split before porting. -/
def CentredLimitFlatComponentStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-5 / 8 : ℝ) ∈ c.times)
      (hq' : (-5 / 8 : ℝ) ∈ c₀.times), c.dim = n ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times ∧
      (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ t' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        c.metric t = c.metric t') ∧
      (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
        IsCompact (closure (riemannianBallOf (c.metric t) q' r))) ∧
      c.toSpaceTime (q, ⟨-5 / 8, hq⟩) = c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩)

/-- **Child 6 (Gen): capture of the past balls and transfer back** (Bamler III lines
7143–7146). Port of `CentredLimitBallCaptureStatement`, **proved at `n = 4`**
(`centredLimitBallCapture`, `CentredLimitBallCaptureClosed.lean:42`, over
`CentredLimitBallCaptureChildren.lean`). Given a static flat `n`-dimensional chart with compact
closed balls through the limit of the centres at shifted time `-5/8`, along the subsequence the
past balls `B(pᵢ, R)` at time `sᵢ - 1/8` have a uniform curvature radius floor and `|Rm| → 0`
over the enlarged window `[sᵢ - 3/16, sᵢ - 1/32]`.

*Why true.* Almost-isometric charts from the compact ball of radius `√2 R + 1` of the complete
flat slice cover the row balls (first exit along row geodesics from `pᵢ`); the worldlines stay
in the constant flow over the enlarged window (paper `[-11/8, -17/16] ⊂ (-3/2, -1)`), where the
convergence is `C^∞` and the limit is flat.

*Edge cases (paper check).* `n = 2`, `n = 3`: capture reads only the chart and the smooth
convergence, never the dimension. *Size.* Port of the `n = 4` capture tree (~500 lines; the
`c.dim = 4` uses become `c.dim = n`). -/
def CentredLimitBallCaptureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-5 / 8 : ℝ) ∈ c.times), c.dim = n → Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times →
    (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ t' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
      c.metric t = c.metric t') →
    (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
      IsCompact (closure (riemannianBallOf (c.metric t) q' r))) →
    (∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ q', metricRm04At (c.metric t) q' = 0) →
    CentredLimitPointsConverge C κ (fun _ => -5 / 8) (fun j => p (φ (κ j)))
      (c.toSpaceTime (q, ⟨-5 / 8, hq⟩)) →
    (∀ Rb : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop,
      PastBallRadiusFloor (X (φ (κ j))) (p (φ (κ j))) (s (φ (κ j))) Rb ρ) ∧
    (∀ Rb η : ℝ, 0 < η → ∀ᶠ j in atTop,
      PastBallCurvatureSmall (X (φ (κ j))) (p (φ (κ j))) (s (φ (κ j))) Rb η)

/-! ## The assembly (port of `centredLimit_pastFlat_of_children` and
`centredLimit_subseq_of_children`) -/

section Assembly

variable {n : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}

/-- **`Rm ≡ 0` on dimension-`n` chart slices before shifted time `-1/2`**, over children 3
and 4 and the proved `twoSplitRicciFlatFlatness` (`d = n`, `k = n - 2`). -/
theorem centredLimit_pastFlatGen [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    (hsplit : CentredLimitPastSplittingStatementGen.{u} E n)
    (hric : CentredLimitPastRicciFlatStatementGen.{u} E n)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) :
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0 := by
  have hflat : TwoSplitRicciFlatFlatnessStatement.{u} := twoSplitRicciFlatFlatness
  intro c t ht ht' hcd q
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hcd]; omega⟩
  obtain ⟨yinf, hsm, hgr, hhe⟩ :=
    hsplit hdim h2 A X y s p B δ D h Y hent φ R C hlim c t ht ht' hcd
  exact hflat c.dim c.Carrier (c.metric t) (n - 2) (by omega) yinf hsm hgr hhe
    (hric hdim h2 hWA A X y s p B δ D h Y hent φ R C hlim c t ht ht') q

/-- **Every subsequence has a further subsequence with the floor and the flatness**, over
children 2–6 and the proved dimension-free adapter children 2, 6, 8 and Prop 16.1. -/
theorem centredLimit_subseqGen [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (h2 : 2 ≤ n) (hWA : WorkingAssumptionStatement.{u} E 2)
    (hclaim : CentredLimitCentreClaimStatementGen.{u} E n)
    (hsplit : CentredLimitPastSplittingStatementGen.{u} E n)
    (hric : CentredLimitPastRicciFlatStatementGen.{u} E n)
    (hcomp : CentredLimitFlatComponentStatementGen.{u} E n)
    (hcap : CentredLimitBallCaptureStatementGen.{u} E n)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) {Y : ℝ}
    (hent : h.PastPoleEntropy Y) (ψ₀ : ℕ → ℕ) (hψ₀ : StrictMono ψ₀) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      (∀ Rb : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop,
        PastBallRadiusFloor (X (ψ₀ (κ j))) (p (ψ₀ (κ j))) (s (ψ₀ (κ j))) Rb ρ) ∧
      (∀ Rb η : ℝ, 0 < η → ∀ᶠ j in atTop,
        PastBallCurvatureSmall (X (ψ₀ (κ j))) (p (ψ₀ (κ j))) (s (ψ₀ (κ j))) Rb η) := by
  have hcpt : LimitRowSubseqSlabLimitStatement.{u} E := limitRowSubseqSlabLimit
  have hwl : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children limitRowImageWorldlineClose
  have hP161 : EpsRegCodimTwoDomainStatement.{u} E := epsRegCodimTwoDomain
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  obtain ⟨κ₁, hκ₁, R, C, hlim⟩ := hcpt Y (h.pastLimitRow Y hent) htol ψ₀ hψ₀
  obtain ⟨κ₂, hκ₂, c₀, q₀, hq₀, hc₀d, hc₀t, hconv⟩ :=
    hclaim hdim h2 A X y s p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim
  have hRm := centredLimit_pastFlatGen hdim h2 hWA hsplit hric h hent hlim
  obtain ⟨c, q, hq, hq', hcd, hct, hconst, hcpl, heq⟩ :=
    hcomp hP161 hdim h2 A X y s p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim hRm κ₂ hκ₂ c₀ q₀
      hq₀ hc₀d hc₀t hconv
  have hint : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior c₀.times := by
    refine fun t ht => interior_mono hc₀t ?_
    rw [isOpen_Ioo.interior_eq]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hstart : ∀ j, (h.pastLimitRow Y hent ((ψ₀ ∘ κ₁) (κ₂ j))).shiftStart ≤ -5 / 8 := by
    intro j
    rw [h.pastLimitRow_shiftStart]
    have := h.pastInvGe ((ψ₀ ∘ κ₁) (κ₂ j))
    linarith
  have hconv' := hwl Y (h.pastLimitRow Y hent) htol (ψ₀ ∘ κ₁) R C hlim κ₂ hκ₂
    (fun j => p ((ψ₀ ∘ κ₁) (κ₂ j))) c₀ q₀ (-1 / 2) (-5 / 8) hq₀ hq' (by norm_num) hint hstart
    hconv
  rw [← heq] at hconv'
  obtain ⟨hfl, hsm⟩ := hcap hdim h2 A X y s p B δ D h Y hent (ψ₀ ∘ κ₁) R C hlim κ₂ hκ₂
    c q hq hcd hct hconst hcpl (fun t ht q' => hRm c t (hct ht) ht.2 hcd q') hconv'
  exact ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, hfl, hsm⟩

end Assembly

/-- **`CentredPastCurvatureDecayStatementGen` over its six children**, along the identity
subsequence (port of the `n = 4` chain decay ⇐ under-floor ⇐ small curvature ⇐ enlarged floor
and flatness ⇐ core). Child 1 gives the pole entropy `A + C₀`; the core and the subsequence
principles give, for the ball radius `R + 1`, one floor `ρ₁` and `|Rm| → 0` along the whole
sequence; `rowBackwardBallInPastBall` at `K = (ρ₁/2)⁻²` keeps backward balls of radius `σ` in
the ball of radius `R + 1`; `rowBackwardShiBound` and `rowCurvatureInterpolation` turn the
`C⁰` smallness there into `|∇^m Rm| ≤ ε`. -/
theorem centredPastCurvatureDecayGen_of_children {n : ℕ}
    (hadapt : CentredPoleForwardEntropyStatementGen.{u} E)
    (hclaim : CentredLimitCentreClaimStatementGen.{u} E n)
    (hsplit : CentredLimitPastSplittingStatementGen.{u} E n)
    (hric : CentredLimitPastRicciFlatStatementGen.{u} E n)
    (hcomp : CentredLimitFlatComponentStatementGen.{u} E n)
    (hcap : CentredLimitBallCaptureStatementGen.{u} E n) :
    CentredPastCurvatureDecayStatementGen.{u} E n := by
  intro hdim h2 hWA A X y s p B δ D h
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hball : RowBackwardBallInPastBallStatement.{u} E := rowBackwardBallInPastBall
  have hshi : RowBackwardShiBoundStatement.{u} E := rowBackwardShiBound
  have hinterp : RowCurvatureInterpolationStatement.{u} E := rowCurvatureInterpolation
  obtain ⟨C₀, hC₀⟩ := @hadapt this
  have hent : h.PastPoleEntropy (A + C₀) := fun i =>
    hC₀ (X i) (p i) _ _ A (h.pastStartLt i) (h.pastSlab i) (h.kernel_start i)
      (h.pastStartAdd i) (h.regular i) (h.pole_after i) (h.entropy_lower i)
      (h.centre_radius i)
  refine ⟨fun i => i, strictMono_id, ?_⟩
  intro Rb m ε hε
  obtain ⟨ρ₁, hρ₁, hfl⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      PastBallRadiusFloor (X i) (p i) (s i) (Rb + 1) ρ :=
    exists_eventually_of_forall_subseq
      (Q := fun ρ i => PastBallRadiusFloor (X i) (p i) (s i) (Rb + 1) ρ)
      (fun ρ ρ' i hρ hQ x hx t ht => (ENNReal.ofReal_le_ofReal hρ).trans (hQ x hx t ht))
      (fun ψ₀ hψ₀ => by
        obtain ⟨κ, hκ, hfl, -⟩ := centredLimit_subseqGen hdim h2 hWA hclaim hsplit hric hcomp
          hcap h hent ψ₀ hψ₀
        obtain ⟨ρ, hρ, hev⟩ := hfl (Rb + 1)
        exact ⟨κ, hκ, ρ, hρ, hev⟩)
  have hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      PastBallCurvatureSmall (X i) (p i) (s i) (Rb + 1) η := fun η hη =>
    eventually_of_forall_subseq
      (P := fun i => PastBallCurvatureSmall (X i) (p i) (s i) (Rb + 1) η)
      (fun ψ₀ hψ₀ => by
        obtain ⟨κ, hκ, -, hsm⟩ := centredLimit_subseqGen hdim h2 hWA hclaim hsplit hric hcomp
          hcap h hent ψ₀ hψ₀
        exact ⟨κ, hκ, hsm (Rb + 1) η hη⟩)
  obtain ⟨σ, hσ, hσ', hbl⟩ := hball ((ρ₁ / 2)⁻¹ ^ 2)
  obtain ⟨Csh, hsh, hhsh, hCh⟩ := hshi (m + 1) σ hσ
  obtain ⟨η, hη, hηint⟩ := hinterp m Csh hsh ε hhsh hε
  have hη' : 0 < min η (σ⁻¹ ^ 2) := lt_min hη (by positivity)
  filter_upwards [hfl, hsmall _ hη'] with i hi hi' x hx t ht
  have hx' : riemannianEDistOf ((X i).data.S.base.metric (s i - 1 / 8)) (p i) x <
      ENNReal.ofReal Rb := hx
  have ht' : t ∈ Icc (s i - 1 / 8) (s i - 1 / 16) := ht
  have hwin := enlargedPastWindow_subset_regular (h.tol_pos i) (h.tol_le i) (h.regular i)
  have hσ2 : σ ^ 2 ≤ 1 / 256 := by nlinarith
  have hsm : ∀ t' ∈ Icc (t - σ ^ 2) t, ∀ y' : (X i).data.M,
      riemannianEDistOf ((X i).data.S.base.metric (t - σ ^ 2)) x y' < ENNReal.ofReal σ →
      Real.sqrt (normSq0S ((X i).data.S.base.metric t') y' 4
        ((X i).data.S.base.rm04 t' y')) ≤ min η (σ⁻¹ ^ 2) := by
    intro t' ht'' y' hy'
    have ht₂ : t ∈ Icc (s i - 1 / 8) (s i - 1 / 8 + 1 / 16) := ⟨ht'.1, by linarith [ht'.2]⟩
    have hy'R := hbl (X i) (p i) (s i - 1 / 8) Rb hwin
      (fun x' hx'' t'' ht''' => sqrt_normSq_rm_le_of_le_curvatureRadius (X i) hρ₁
        ((X i).domain.regular_subset (hwin ht''')) (hi x' hx'' t'' ht''')) x hx' t ht₂ y' hy'
    exact hi' y' hy'R t' ⟨by linarith [ht''.1, ht'.1], by linarith [ht''.2, ht'.2]⟩
  have hshw := pastShiWindow_subset_regular (h.tol_pos i) (h.tol_le i) hσ hσ' ht' (h.regular i)
  have hb := hCh (X i) x t hshw
    (fun t' ht'' y' hy' => (hsm t' ht'' y' hy').trans (min_le_right _ _))
  refine hηint (X i) t x (fun y' hy' k hk => (hb y' hy').2 k hk) (fun y' hy' => ?_)
  exact (hsm t ⟨sub_le_self _ (sq_nonneg σ), le_rfl⟩ y' (hb y' hy').1).trans
    (min_le_left _ _)

end RicciFlow.Bamler.Structure
