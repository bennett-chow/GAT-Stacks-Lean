/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentGenSplit
import RicciFlow.Bamler.Structure.CentredLimitParallelLinesChildren

/-! # Child (b-α) in dimension `n`: the translations on the slice `-5/8`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7129–7146). Target: `CentredLimitFlatTranslationSliceStatementGen E n`
(`CentredLimitFlatComponentGenSplit.lean`, job J68). Units and pointing as there: shifted time is
paper time divided by two; the rows are `CentredSplitRowsGen.pastLimitRow` pointed at
`(pᵢ, sᵢ + 1/2)`, and the splitting coordinates are read at the row time `sᵢ`.

## The `n = 4` model

`centredLimitFlatTranslationSlice_of_children''` (`CentredLimitParallelLinesChildren.lean:287`)
closes (α) over six children: (α1′) `CentredLimitWindowCoordinateStatement'` (PROVED,
`centredLimitWindowCoordinateReach`), (α2a′) `CentredLimitWindowGradientLinesStatement'` (open),
(α2b) `ParallelGradientTranslationStatement` (PROVED), (αL) `OrthonormalGradientLipschitzStatement`
(PROVED), (α3a′) `CentredLimitWindowFiberOriginStatement'` (open) and (α3b′)
`CentredLimitWindowFiberCompactStatement'` (PROVED, `centredLimitWindowFiberCompact'`).
The 17 open `S1` leaves (`the project notes`) lie under the two open children, in
three groups:

* (G1) the spacetime splitting node `CentredLimitSpacetimeSplittingStatement`
  (`CentredLimitSpacetimeSplittingChildren.lean:182`; Thm 15.50, TeX 5331–5434; leaves 1–12).
  It feeds (α2a′) (`centredLimitWindowGradientLines'_of_spacetimeSplitting`,
  `CentredLimitWindowLinesFromSplitting.lean:180`, with the proved γ2) and (α3a′) through κ4
  (`centredLimitWindowComponentClosed_of_spacetimeSplitting`,
  `CentredLimitWindowComponentClosedSplitting.lean:176`).
* (G2) the fiber constancy κ1 `CentredLimitWindowFiberConstancyStatement`
  (`CentredLimitWindowFiberOriginChildren.lean:96`; leaf 17 LinkStepCapture, Bamler II
  Thm 9.24, 9.31(c)). It feeds (α3a′) through κ1 and κ3.
* (G3) the level survival AC-L `CentredWindowLevelSurvivorClosedStatement`
  (`CentredLimitWindowComponentClosedSplitting.lean:105`; leaves 13–16, TeX 7137–7143). It feeds
  (α3a′) through κ4.

## This file

The `n = 4` closer reads the vocabulary of the window component (`windowSlicePoints`,
`windowSliceComponent`, `windowCentrePoint`, `windowVec`, `WindowFiberLink`) at slice dimension
`4` and with `ℝ²`. None of it is dimension-free as stated, and neither are the generic children
(α2b), (αL) (they fix `Fin 2`). So the port has one level of Gen nodes, one per `n = 4` child:

* vocabulary in dimension `n` with `k` coordinates (`windowSlicePointsGen`, …, proved here);
* six child Props, each the dimension-`n` form of the `n = 4` child (`Fin 4 ↦ Fin n`,
  `Fin 2 ↦ Fin (n - 2)` or `Fin k`, the `n = 4` row bundle replaced by `CentredSplitRowsGen`
  with row times `sᵢ`): (α1′-Gen), (α2a′-Gen) ⊇ G1, (α2b-Gen), (αL-Gen),
  (α3a′-Gen) ⊇ G1, G2, G3, (α3b′-Gen);
* `centredLimitFlatTranslationSliceGen_of_children`: the target over the six.

Four of the six are PROVED at `n = 4` and are ports; G1–G3 sit under (α2a′-Gen) and (α3a′-Gen).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The window component in dimension `n` (proved; ports of the `n = 4` vocabulary) -/

section Window

variable {I : Set ℝ}

/-- **The window points of the slice `-5/8` in dimension `n`**: the points of
`SliceManifold F (-5/8) n` lying at time `-5/8` on a regular chart whose times contain
`(-3/4, -1/2)` (port of `windowSlicePoints`). -/
def windowSlicePointsGen (F : MetricFlow.{u} I) (n : ℕ) : Set (SliceManifold F (-5 / 8) n) :=
  {x | ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-5 / 8 : ℝ) ∈ c'.times),
    Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.times ∧
    c'.toSpaceTime (b, ⟨-5 / 8, h₁⟩) = ((x : F.regularPart) : F.SpaceTime)}

/-- The window points are open in the slice manifold (port of `isOpen_windowSlicePoints`). -/
theorem isOpen_windowSlicePointsGen (F : MetricFlow.{u} I) (n : ℕ) :
    IsOpen (windowSlicePointsGen F n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨c', b, h₁, hJ, hb⟩
  have ht := mem_openTimes_of_window c' hJ
  have hn : c'.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq x c' h₁ hb
  refine ⟨range (c'.toSliceManifold ht hn), ?_, c'.isOpen_range_toSliceManifold ht hn, b, ?_⟩
  · rintro _ ⟨b', rfl⟩
    exact ⟨c', b', ht.1, hJ, rfl⟩
  · exact SliceManifold.ext (Subtype.ext hb)

/-- **The window component through `x₀` in dimension `n`**, an open set of the slice manifold
(port of `windowSliceComponent`). -/
def windowSliceComponentGen (F : MetricFlow.{u} I) {n : ℕ} (x₀ : SliceManifold F (-5 / 8) n) :
    Opens (SliceManifold F (-5 / 8) n) :=
  haveI := ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin n))
    (M := SliceManifold F (-5 / 8) n)
  ⟨connectedComponentIn (windowSlicePointsGen F n) x₀,
    (isOpen_windowSlicePointsGen F n).connectedComponentIn⟩

/-- The restricted slice metric on the window component (port of `windowSliceMetric`). -/
def windowSliceMetricGen (F : MetricFlow.{u} I) {n : ℕ} (x₀ : SliceManifold F (-5 / 8) n) :
    SmoothRiemannianMetric (𝓡 n) (windowSliceComponentGen F x₀) :=
  (SliceManifold.metric F (-5 / 8) n).restrictOpen (windowSliceComponentGen F x₀)

/-- Every point of the window component is a window point. -/
theorem windowSliceComponentGen_subset (F : MetricFlow.{u} I) {n : ℕ}
    (x₀ : SliceManifold F (-5 / 8) n) :
    ((windowSliceComponentGen F x₀ : Opens _) : Set (SliceManifold F (-5 / 8) n)) ⊆
      windowSlicePointsGen F n :=
  connectedComponentIn_subset _ _

/-- **The worldline point `c₀(q₀, -5/8)`** as a point of the `n`-dimensional slice manifold
(port of `windowCentrePoint`). -/
def windowCentrePointGen {F : MetricFlow.{u} I} {n : ℕ} (c₀ : F.RegularChart) (q₀ : c₀.Carrier)
    (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times) : SliceManifold F (-5 / 8) n :=
  c₀.toSliceManifold (mem_openTimes_of_window c₀ (window_subset_Ioo.trans hc₀t)) hc₀d q₀

/-- The worldline point lies in its window component. -/
theorem windowCentrePointGen_mem {F : MetricFlow.{u} I} {n : ℕ} (c₀ : F.RegularChart)
    (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times) :
    windowCentrePointGen c₀ q₀ hc₀d hc₀t ∈
      windowSliceComponentGen F (windowCentrePointGen c₀ q₀ hc₀d hc₀t) :=
  mem_connectedComponentIn ⟨c₀, q₀, (window_subset_Ioo.trans hc₀t) ⟨by norm_num, by norm_num⟩,
    window_subset_Ioo.trans hc₀t, rfl⟩

/-- **The link of a level point at `-1/2` to a slice point at `-5/8`** in dimension `n` (port of
`WindowFiberLink`): one regular chart over `[-5/8, -1/2]` through both. -/
def WindowFiberLinkGen {F : MetricFlow.{u} I} {n : ℕ} (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (q' : c.Carrier) (x : SliceManifold F (-5 / 8) n) : Prop :=
  ∃ (c' : F.RegularChart) (b : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
    (h₂ : (-5 / 8 : ℝ) ∈ c'.times),
    uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times ∧
    c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
    c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)

end Window

/-- The `ℝᵏ`-vector of `k` real functions (port of `windowVec`). -/
def windowVecGen {M : Type*} {k : ℕ} (yS : Fin k → M → ℝ) (x : M) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a => yS a x

/-- The normalized splitting coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` of a row family with `k`
coordinates, at every time (port of `centredPoleCoords`, centre times `sᵢ`). -/
def centredPoleCoordsGen {M : ℕ → Type*} {k : ℕ} (B : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (y : ∀ i, Fin k → ℝ → M i → ℝ) (s : ℕ → ℝ) (p : ∀ i, M i) :
    ∀ i, Fin k → ℝ → M i → ℝ :=
  fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i))

/-! ## The six children -/

/-- **Child (α1′-Gen): `y∞` on the window component, with the reach of its slice convergence**
(Bamler III lines 7123–7131, `Lem_conv_P_star`, `Thm_limit_from_strong_splitting`; Bamler II
Theorem 9.31(c)). For every window component `S` of the slice `-5/8` of the `n`-dimensional
limit and every subsequence `κ₁` there are a slice convergence `Lc` of the rows onto `S` whose
chart images of every `x ∈ S` converge within `C` along `κ₁` to `x`, a further subsequence `ψ`
and a coordinate limit `yS : S → ℝ^{n-2}` of the normalized splitting maps along `κ₁ ∘ ψ`, with
orthonormal gradients and zero Hessian.

*Why true.* The glued maps of Bamler II Theorem 9.31 read on the flow-box chart of `S` give
`Lc`, and their `point_tendsto` is the reach. The `n - 2` strong splitting maps are uniformly
`C^∞_loc`-bounded on `ℛ` (`Lem_splitting_map_HE_control_beyond`), so a subsequence converges
(Arzelà–Ascoli), and `Thm_limit_from_strong_splitting` gives the identities. No step uses
`n = 4`. *`n = 4` counterpart:* `CentredLimitWindowCoordinateStatement'`, PROVED
(`centredLimitWindowCoordinateReach`, `CentredLimitWindowCoordinateReachProof.lean:77`, 164
lines); no open leaves. *Paper check.* `n = 2` (`k = 0`): `yS : Fin 0 → …` is empty, the limit
and identities are vacuous; the content is the slice convergence with the reach (Thm 9.31).
`n = 3` (`k = 1`): one coordinate, a unit-gradient parallel function on `S`. *Size.* Port of
the 164-line `n = 4` proof. -/
def CentredLimitWindowCoordinateStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) n) (κ₁ : ℕ → ℕ), StrictMono κ₁ →
    ∃ Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8) (windowSliceMetricGen R.flow x₀),
      (∀ x : windowSliceComponentGen R.flow x₀, CentredLimitPointsConverge C κ₁
        (fun _ => -5 / 8) (fun j => Lc.chart (κ₁ j) x)
        (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yS : Fin (n - 2) → windowSliceComponentGen R.flow x₀ → ℝ,
        Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ₁ ∘ ψ) yS ∧
        (∀ a b x, (windowSliceMetricGen R.flow x₀).inner x
          (gradientFun (windowSliceMetricGen R.flow x₀) (yS a) x)
          (gradientFun (windowSliceMetricGen R.flow x₀) (yS b) x) = if a = b then 1 else 0) ∧
        ∀ a x, hessTensorAt (windowSliceMetricGen R.flow x₀) (yS a) x = 0

/-- **Child (α2a′-Gen): the gradient lines of a reach-tied `yS` are complete in the window
component** (Bamler III line 7131, `Thm_limit_from_strong_splitting` (v), the splitting
`ℛ_{(-∞,-1)} ≅ ℛ' × ℝ^{n-2}`; Theorem 15.50, TeX 5331–5434). With a slice convergence `Lc` onto
the window component `S` reaching every `x ∈ S` along `κ₁`, and a coordinate limit `yS` along
`κ₁ ∘ ψ` with orthonormal parallel gradients, each `∇yS_a` has a complete integral curve through
every point of `S`.

*Why true.* By the reach, `yS = y∞|_S` for the tied `y∞` of Theorem 15.50 (v) on the limit
(`CentredLimitPointTieAt.eq_of_coordinateLimit`), whose `n - 2` gradient lines are complete in
each window slice; the translations commute with the time flow, so they preserve the window
component. *`n = 4` counterpart:* `CentredLimitWindowGradientLinesStatement'`
(`CentredLimitParallelLinesChildren.lean:109`), OPEN; closed by
`centredLimitWindowGradientLines'_of_spacetimeSplitting`
(`CentredLimitWindowLinesFromSplitting.lean:180`) over G1 (the splitting node
`CentredLimitSpacetimeSplittingStatement`, S1 leaves 1–12) and the proved γ2. *Paper check.*
`n = 2` (`k = 0`): `a : Fin 0`, so the statement is vacuous (true). `n = 3` (`k = 1`): one line
field, `ℛ_{(-∞,-1)} ≅ ℛ' × ℝ`. *Size.* Split next: G1 in dimension `n` (the splitting node,
leaves 1–12) and the port of the 66-line `_of_spacetimeSplitting` glue. -/
def CentredLimitWindowGradientLinesStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (x₀ : SliceManifold R.flow (-5 / 8) n)
      (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8) (windowSliceMetricGen R.flow x₀))
      (κ₁ : ℕ → ℕ), StrictMono κ₁ →
      (∀ x : windowSliceComponentGen R.flow x₀, CentredLimitPointsConverge C κ₁
        (fun _ => -5 / 8) (fun j => Lc.chart (κ₁ j) x)
        (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow x₀ → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ₁ ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow x₀).inner x
        (gradientFun (windowSliceMetricGen R.flow x₀) (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow x₀) (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow x₀) (yS a) x = 0) →
      ∀ a (x : windowSliceComponentGen R.flow x₀), ∃ γ : ℝ → windowSliceComponentGen R.flow x₀,
        γ 0 = x ∧ IsMIntegralCurve γ (gradientFun (windowSliceMetricGen R.flow x₀) (yS a))

/-- **Child (α2b-Gen, generic): complete parallel orthonormal gradients generate the
`ℝᵏ`-translations** (Bamler III line 7131, the splitting `ℛ' × ℝ^{n-2}`). On a Hausdorff
Riemannian manifold, `k` smooth functions with orthonormal parallel gradients whose integral
curves are complete give a continuous `ℝᵏ`-action `Φ` with `ȳ(Φ(x, v)) = ȳ(x) + v`, each
`Φ(·, v)` preserving the Riemannian distance, and `d(x, Φ(x, v)) ≤ |v|`.

*Why true.* Parallel gradients commute (torsion free), so `commutingFlowAction` (Lee Thm 9.42,
any finite index type) gives the action; `ȳ` moves at unit rate along it, and the time-one flows
of parallel fields are isometries. *`n = 4` counterpart:* `ParallelGradientTranslationStatement`
(`k = 2`), PROVED (`parallelGradientTranslation`, `ParallelGradientTranslationProof.lean:42`,
190 lines, already at any slice dimension `d`; `Fin 2` enters only as the index type of
`commutingFlowAction` and of the sums). *Paper check.* `k = 0` (`n = 2`): `Φ(x, 0) = x`, all
clauses trivial. `k = 1` (`n = 3`): the flow of one parallel unit field. *Size.* Port of the
190-line proof, `Fin 2 ↦ Fin k`. -/
def ParallelGradientTranslationStatementGen : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    (∀ a x, hessTensorAt g (yS a) x = 0) →
    (∀ a x, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ (gradientFun g (yS a))) →
    ∃ Φ : M × EuclideanSpace ℝ (Fin k) → M, Continuous Φ ∧ (∀ x, Φ (x, 0) = x) ∧
      (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) ∧
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) ∧
      (∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x') ∧
      ∀ x v, riemannianEDistOf g x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖

/-- **Child (αL-Gen, generic): orthonormal gradients make `ȳ : M → ℝᵏ` `1`-Lipschitz.**

*Why true.* For a `C¹` path `γ`, `|(ȳ ∘ γ)'|² = Σ_a ⟨∇y_a, γ'⟩² ≤ |γ'|²` (Bessel, any finite
orthonormal family), so `|ȳ(x) - ȳ(x')| ≤ L(γ)`; take the infimum. *`n = 4` counterpart:*
`OrthonormalGradientLipschitzStatement` (`k = 2`), PROVED (`orthonormalGradientLipschitz`,
`OrthonormalGradientLipschitzProof.lean:141`, 219 lines). *Paper check.* `k = 0`: `ȳ` is
constant `0`, so `edist = 0`. `k = 1`: `|∇y| = 1` gives `1`-Lipschitz. *Size.* Port of the
219-line proof, `Fin 2 ↦ Fin k`. -/
def OrthonormalGradientLipschitzStatementGen : Prop :=
  ∀ (d k : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a)) →
    (∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0) →
    ∀ x x', edist (windowVecGen yS x) (windowVecGen yS x') ≤ riemannianEDistOf g x x'

/-- **Child (α3a′-Gen): the fiber `{ȳ = 0}` of `S` and the level set `Σ∞` of `yinf`
correspond** (Bamler III lines 7140–7143: "the image `Σ⁰∞(t)` of `Σ⁰∞` under the flow of the
time vector field corresponds to `ℛ'⁰_t × {0}`"). The binders of (b-α), the reach-tied `Lc`,
`yS` of (α1′-Gen) and the translations `Φ` of (α2b-Gen). (Forward) every `x ∈ S` with
`ȳ(x) = 0` is linked (`WindowFiberLinkGen`) to a point `q'` of the component of `q` in `c` with
`yinf(q') = 0`. (Closure) a level point `q'` of that component in the closure of the linked
level points is itself linked to a fiber point of `S`.

*Why true.* (i) Time constancy (G2, κ1): `y∞` is parallel and solves the heat equation, so the
reach at `-5/8` and the tie `htie` at `-1/2` identify `ȳ` on `S` with `yinf` along worldlines.
(ii) The linked fiber points form an open (κ2) and closed (κ3, from κ1) subset of the connected
fiber `{ȳ = 0} ∩ S` (`Φ`-projection of the connected `S`), containing `x₀`; closedness uses
`hfib` and the isometric time flow (flatness). (iii) The closure clause (κ4): a limit of linked
level points flows back (`hsurv`) into the window component (G3 AC-L, with G1 for the product
structure of the flow-out). No step uses `n = 4`. *`n = 4` counterpart:*
`CentredLimitWindowFiberOriginStatement'`
(`CentredLimitFlatTranslationSliceChildrenPrime.lean:151`), OPEN; closed by
`centredLimitWindowFiberOrigin_of_children'`
(`CentredLimitWindowFiberOriginProof.lean:68`) over κ1 (G2, leaf 17), κ3 (⇐ κ1) and κ4
(⇐ A-closed ⇐ G1 + AC-T proved + G3 AC-L, leaves 1–16). *Paper check.* `n = 2` (`k = 0`):
`ȳ = 0` on all of `S`, so (Forward) says every window point at `-5/8` flows forward to the
component of `q` in 7a's chart (lines 7142–7145 with `Σ = ℛ`, `ℛ' = ℛ`); `yinf` is empty.
`n = 3` (`k = 1`): `Σ⁰∞` a complete flat surface, `{ȳ = 0} = ℛ'⁰_{-5/8} × {0}`. *Size.* Split
next over G1, G2, G3 in dimension `n` (ports of the κ1–κ4 closers, κ2 proved). -/
def CentredLimitWindowFiberOriginStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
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
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      windowVecGen yS x = 0 →
      ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
        WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)) ∧
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
          WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
      ∃ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        windowVecGen yS x = 0 ∧ WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)

/-- **Child (α3b′-Gen): the fiber `{ȳ = 0}` meets closed balls of `S` in compact sets**
(Bamler III lines 7140–7143). The binders of (α3b′) in dimension `n`: the two clauses of
(α3a′-Gen), the translations `Φ` with the isometry and move bounds, and `ȳ` `1`-Lipschitz.

*Why true.* The linked level point `f(x)` of a fiber point is unique (charts compatible under
`H`-concentration) and `f` is locally `1`-Lipschitz (isometric time flow on `[-5/8, -1/2]`,
flatness); a path of `S` of length `≤ 2r + ε` projects by `Φ(·, -ȳ)` (`2`-Lipschitz) to a fiber
path whose `f`-image has length `≤ 4r + 2ε`, so the `f(xₖ)` of fiber points in a closed ball lie
in one compact set of `hfib`; a limit point is linked back to a fiber point by the closure
clause, and the local inverse flow gives sequential compactness. No step uses `n = 4`.
*`n = 4` counterpart:* `CentredLimitWindowFiberCompactStatement'`
(`CentredLimitFlatTranslationSliceChildrenPrime.lean:245`), PROVED
(`centredLimitWindowFiberCompact'`, `FlatIsometricActionMoveBoundClosed.lean:45`, over the
proved β1a/flat-isometric-chart tree); no open leaves. *Paper check.* `n = 2` (`k = 0`): the
fiber is `S`, so the claim is that closed balls of `S` are compact (the window component of a
complete flat surface flow, lines 7142–7146). `n = 3` (`k = 1`): `ℛ'⁰_{-5/8} × {0}` is
complete. *Size.* Port of the `n = 4` tree (several hundred lines; split per file if a port
passes ~300). -/
def CentredLimitWindowFiberCompactStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hc₀d : c₀.dim = n)
      (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times)
      (c : R.flow.RegularChart) (q : c.Carrier) (hq : (-1 / 2 : ℝ) ∈ c.times)
      (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (yS a)) →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
      (∀ x x' v, riemannianEDistOf
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) (Φ (x, v))
          (Φ (x', v)) =
        riemannianEDistOf (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          x x') →
      (∀ x x', edist (windowVecGen yS x) (windowVecGen yS x') ≤ riemannianEDistOf
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) x x') →
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        windowVecGen yS x = 0 →
        ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
          WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)) →
      (∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
        q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
          (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
            WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
        ∃ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
          windowVecGen yS x = 0 ∧
            WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)) →
    ∀ (q' : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) (r : ℝ),
      IsCompact ({x | windowVecGen yS x = 0} ∩ closure (riemannianBallOf
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) q' r))

/-! ## The assembly -/

/-- **(b-α) `CentredLimitFlatTranslationSliceStatementGen` over the six Gen children** (port of
`centredLimitFlatTranslationSlice_of_children''`). (α1′-Gen) gives `Lc`, its reach along
`κ ∘ κ'`, `ψ` and `yS` once; (α2a′-Gen) gives the complete lines, (α2b-Gen) the translations
`Φ`, (αL-Gen) the Lipschitz bound, (α3a′-Gen) the two fiber clauses, which (α3b′-Gen) turns
into compactness. `S` is the window component through `c₀(q₀, -5/8)`, `ȳ = windowVecGen yS`. -/
theorem centredLimitFlatTranslationSliceGen_of_children {n : ℕ}
    (h1 : CentredLimitWindowCoordinateStatementGen'.{u} E n)
    (h2a : CentredLimitWindowGradientLinesStatementGen'.{u} E n)
    (h2b : ParallelGradientTranslationStatementGen.{u})
    (hL : OrthonormalGradientLipschitzStatementGen.{u})
    (h3a : CentredLimitWindowFiberOriginStatementGen'.{u} E n)
    (h3b : CentredLimitWindowFiberCompactStatementGen'.{u} E n) :
    CentredLimitFlatTranslationSliceStatementGen.{u} E n := by
  intro _ hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨Lc, hreach, ψ, hψ, yS, hcl, hgr, hhe⟩ := h1 hdim h2 A X y s p B δ D h Y hent φ R
    C hlim (windowCentrePointGen c₀ q₀ hc₀d hc₀t) (κ ∘ κ') (hκ.comp hκ')
  have hlines := h2a hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim
    (windowCentrePointGen c₀ q₀ hc₀d hc₀t) Lc (κ ∘ κ') (hκ.comp hκ') hreach ψ hψ yS hcl hgr hhe
  obtain ⟨Φ, hΦ, hΦ0, hadd, hshift, hiso, hmove⟩ :=
    h2b n (n - 2) _ (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) yS
      hcl.1 hgr hhe hlines
  have hlip := hL n (n - 2) _ (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
    yS hcl.1 hgr
  obtain ⟨hfwd, hback⟩ := h3a hP161 hdim h2 A X y s p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hcpt := h3b hdim h2 R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hRm c₀ q₀ hc₀d hc₀t
    c q hq yinf hcd hint hfib yS hcl.1 hgr hhe Φ hΦ hΦ0 hadd hshift hiso hlip hfwd hback
  refine ⟨windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
    ⟨windowCentrePointGen c₀ q₀ hc₀d hc₀t, windowCentrePointGen_mem c₀ q₀ hc₀d hc₀t⟩,
    (window_subset_Ioo.trans hc₀t) ⟨by norm_num, by norm_num⟩, windowVecGen yS, Φ, rfl,
    fun x hx => windowSliceComponentGen_subset _ _ hx, hΦ, fun x => ?_, fun x => ?_, hmove, hlip,
    hcpt⟩
  · rw [hshift]
    exact add_neg_cancel _
  · rw [hadd, neg_add_cancel, hΦ0]

end RicciFlow.Bamler.Structure
