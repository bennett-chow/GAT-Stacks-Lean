/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowComponentSurvivalGenSplit
import RicciFlow.Bamler.Structure.RegularChartWorldlineUniqueProof

/-! # Child (AC-L-Gen) of (κ4-Gen): level survivors are closed, split along the `n = 4` tree

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7144. Target: (AC-L-Gen) `CentredWindowLevelSurvivorClosedStatementGen E n`
(`CentredLimitWindowComponentSurvivalGenSplit.lean`), job J351. Port rules: `4 ↦ n`,
`Fin 2 ↦ Fin (n - 2)`, `h.limitRow ↦ h.pastLimitRow Y hent`, `windowSurvivorSet ↦
windowSurvivorSetGen`; `IsLimitRowSlabLimit` and the chart lemmas are reused unchanged.

## The `n = 4` tree, ported

* `windowLevelFlowOut` (`CentredWindowLevelSurvivorClosedChildren.lean:75`) ↦
  `windowLevelFlowOutGen` (any number `k` of level functions): the flow-out `⋃_τ Σ⁰(τ)` of
  line 7141.
* (AC-L) ⇐ (AC-L-i) + (AC-L-ii) (`centredWindowLevelSurvivorClosed_of_children`, `:228`) ↦
  `centredWindowLevelSurvivorClosedGen_of_children`, proved.
* (AC-L-i) ⇐ (i-a) SliceClosed + (i-b) TimeSlice (`centredWindowLevelFlowOutClosed_of_children`,
  `CentredWindowLevelFlowOutClosedProof.lean:206`) ↦
  `centredWindowLevelFlowOutClosedGen_of_children`, proved.
* (i-b) TimeSlice, proved at `n = 4` (`centredWindowLevelFlowOutTimeSlice`,
  `CentredWindowLevelFlowOutTimeSliceProof.lean:40`) ↦ `centredWindowLevelFlowOutTimeSliceGen`,
  proved (it uses only `hlim`, `hint`, `hsurv`).
* (i-a) SliceClosed ⇐ (i-a-1) SliceBounded + (i-a-2) backward worldline agreement
  (`centredWindowLevelFlowOutSliceClosed_of_children`, untracked
  `CentredWindowLevelFlowOutSliceClosedProof.lean:171`, not imported) ↦
  `centredWindowLevelFlowOutSliceClosedGen_of_bounded`, proved over (i-a-1-Gen) ALONE: (i-a-2)
  is replaced by the proved `regularChart_worldline_eq_of_eq` with the time independence of
  transitions from `hlim` (`H`-concentration). For this, (i-a-1-Gen) also records that the
  approximating time-`τ` points are regular (they are flow-out points, so this costs nothing).
* (AC-L-ii) ⇐ (ii-a) SurvivorReach + (ii-b) FlowOutSurvivor
  (`centredWindowLevelFlowOutIdent_of_children`, `CentredWindowLevelFlowOutIdentProof.lean:208`)
  ↦ `centredWindowLevelFlowOutIdentGen_of_children`, proved.

Open Gen leaves (each open at `n = 4` too): (i-a-1-Gen)
`CentredWindowLevelFlowOutSliceBoundedStatementGen`, (ii-a-Gen)
`CentredWindowLevelSurvivorReachStatementGen`, (ii-b-Gen)
`CentredWindowLevelFlowOutSurvivorStatementGen`. Assemblies: (AC-L-Gen) and (κ4-Gen)
`CentredLimitWindowLevelSurvivalStatementGen` over these three
(`centredWindowLevelSurvivorClosedGen_of_leaves`, `centredLimitWindowLevelSurvivalGen_of_leaves`).
No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, or `NashRowOriginalRadius*`
is used.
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

/-- **The window flow-out of `Σ⁰`, any number of level functions** (port of
`windowLevelFlowOut`, `Fin 2 ↦ Fin k`): regular points at window times `τ` lying on a regular
chart `c'` over `[τ, -1/2]` whose point at `-1/2` is `c(q', -1/2)` for a point `q'` of the
connected component of `q` with `yinf(q') = 0`. For `k = 0` the level condition is empty. -/
def windowLevelFlowOutGen {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (q : c.Carrier) (yinf : Fin k → c.Carrier → ℝ) :
    Set F.regularPart :=
  {x | ((x : F.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) ∧
    ∃ (c' : F.RegularChart) (b : c'.Carrier) (τ : c'.times) (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
      (q' : c.Carrier), uIcc (τ : ℝ) (-1 / 2) ⊆ c'.times ∧ c'.toSpaceTime (b, τ) = x ∧
      c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
      q' ∈ connectedComponent q ∧ ∀ a, yinf a q' = 0}

/-! ## The children (binders of (AC-L-Gen) before its conclusion) -/

/-- **Child (AC-L-i-Gen): the flow-out of `Σ⁰` is closed in the window region** (port of
`CentredWindowLevelFlowOutClosedStatement`, `CentredWindowLevelSurvivorClosedChildren.lean:87`;
Bamler III lines 7137–7143, `Σ⁰` complete). A regular point at a window time in the closure of
`windowLevelFlowOutGen` lies in it.

*Why true.* The backward worldline map `F_τ : Σ⁰ → {u' = 0} ∩ ℛ_τ` (from `hsurv`) is a local
isometry (`Rm = 0` before `-1/2`, `hRm`) from the complete `Σ⁰` (`hfib`), so a covering onto a
component of the level set, which is closed; the dimension plays no role. False without `hfib`
(`Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean`, `n = 4`). *Size.* Closed here over
(i-a-1-Gen) by `centredWindowLevelFlowOutClosedGen_of_bounded`. -/
def CentredWindowLevelFlowOutClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' windowLevelFlowOutGen c hq q yinf) →
      w' ∈ windowLevelFlowOutGen c hq q yinf

/-- **Child (AC-L-ii-Gen): level survivors are the flow-out of `Σ⁰`** (port of
`CentredWindowLevelFlowOutIdentStatement`, `CentredWindowLevelSurvivorClosedChildren.lean:159`;
Bamler III lines 7140–7143). At a window time a regular point is a window survivor of `S` with
`y∞ = 0` iff it lies in the flow-out.

*Why true.* As at `n = 4`, with `ℝ²` replaced by `ℝ^{n-2}`: the window component `S` is
`(S ∩ {u' = 0}) × ℝ^{n-2}` under the slice action, and both sides are the worldlines of `Σ⁰`.
`n = 2`: `u'`, `yinf` are vacuous and both sides are the window worldlines through the
component of `q`. *Size.* Closed here over (ii-a-Gen) + (ii-b-Gen). -/
def CentredWindowLevelFlowOutIdentStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      ((x ∈ windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ∧ ∀ a, u' a x = 0) ↔
        x ∈ windowLevelFlowOutGen c hq q yinf)

/-- **Child (AC-L-i-a-Gen): the flow-out is closed in each window slice** (port of
`CentredWindowLevelFlowOutSliceClosedStatement`, `CentredWindowLevelFlowOutClosedProof.lean:64`).
A regular point at a window time in the closure of the flow-out points of its own time lies in
the flow-out. Uses `hfib` (the compactness of `{yinf = 0} ∩ closure (B(q, r))`). *Size.* Closed
here over (i-a-1-Gen) by `centredWindowLevelFlowOutSliceClosedGen_of_bounded`. -/
def CentredWindowLevelFlowOutSliceClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time})) →
      w' ∈ windowLevelFlowOutGen c hq q yinf

/-- **Child (AC-L-i-b-Gen): time uniformity of the flow-out** (port of
`CentredWindowLevelFlowOutTimeSliceStatement`, `CentredWindowLevelFlowOutClosedProof.lean:136`;
the flow of `∂_𝔱` on the window). A regular point at a window time in the closure of the
flow-out is in the closure of the flow-out points of its own time. *Size.* Proved below,
`centredWindowLevelFlowOutTimeSliceGen` (port of `centredWindowLevelFlowOutTimeSlice`). -/
def CentredWindowLevelFlowOutTimeSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' windowLevelFlowOutGen c hq q yinf) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time}))

/-- **Child (AC-L-i-a-1-Gen): bounded lifts** (port of
`CentredWindowLevelFlowOutSliceBoundedStatement`, untracked
`CentredWindowLevelFlowOutSliceClosedProof.lean:80`; Bamler III lines 7137–7143, `F_τ` a local
isometry). Under the binders of (i-a-Gen): every neighbourhood of `w'` contains the time-`τ`
point, regular, of a chart worldline over `[τ, -1/2]` from a level point `q'` of the component
of `q`, with `q'` in one fixed closed ball around `q`.

*Change from `n = 4`.* The conclusion also records `IsRegularPoint` of the approximating point
(the glue then uses the proved worldline uniqueness instead of the `n = 4` child (i-a-2), which
is stated for arbitrary metric flows without `H`-concentration). This costs nothing: the points
come from the flow-out, which lies in `ℛ`.

*Why true.* `F_τ : Σ⁰ → ℛ_τ` is a local isometry (`hRm`, the time link puts its image in
`{u' = 0}`), so short level-set paths from flow-out points near `w'` to `w'` lift to short paths
in `Σ⁰`; the base points stay at bounded distance from the base point of one fixed flow-out
point. Dimension-free. Does not use `hfib` (it holds in the toy refuting (i-a) without `hfib`).
*`n = 4` status.* OPEN. *Size.* 250–400 (local isometry of `F_τ` from `hRm`; path lifting). -/
def CentredWindowLevelFlowOutSliceBoundedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time})) →
      ∃ r : ℝ, ∀ V ∈ 𝓝 (w' : R.flow.SpaceTime), ∃ (c' : R.flow.RegularChart)
        (b : c'.Carrier) (hτ : ((w' : R.flow.SpaceTime).time : ℝ) ∈ c'.times)
        (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (q' : c.Carrier),
        uIcc ((w' : R.flow.SpaceTime).time : ℝ) (-1 / 2) ⊆ c'.times ∧
        R.flow.IsRegularPoint (c'.toSpaceTime (b, ⟨_, hτ⟩)) ∧
        c'.toSpaceTime (b, ⟨_, hτ⟩) ∈ V ∧
        c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
        q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
        q' ∈ closure (riemannianBallOf (c.metric (-1 / 2)) q r)

/-- **Child (AC-L-ii-a-Gen): level window survivors reach `Σ⁰`** (port of
`CentredWindowLevelSurvivorReachStatement`, `CentredWindowLevelFlowOutIdentProof.lean:68`;
Bamler III lines 7140–7143). A regular point at a window time that is a window survivor of `S`
with `u' = 0` lies in the flow-out of `Σ⁰`.

*Why true.* As at `n = 4` (module docstring of `CentredWindowLevelFlowOutIdentProof.lean`): the
slice action preserves `S` ((AC-T-Gen), proved), so `S ≅ L × ℝ^{n-2}`, `L = S ∩ {u' = 0}`
connected; the backward worldline map of the complete `Σ⁰` is a covering onto a component of
`L`, hence onto `L`; worldline uniqueness carries the time-`-5/8` point to `x`; the time link
`u'(c'(b, τ)) = yinf(q')` gives `yinf(q') = 0`. `n = 2`: `L = S`. *`n = 4` status.* OPEN.
*Size.* 300–450. -/
def CentredWindowLevelSurvivorReachStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      x ∈ windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → (∀ a, u' a x = 0) →
      x ∈ windowLevelFlowOutGen c hq q yinf

/-- **Child (AC-L-ii-b-Gen): the flow-out consists of level window survivors** (port of
`CentredWindowLevelFlowOutSurvivorStatement`, `CentredWindowLevelFlowOutIdentProof.lean:139`;
Bamler III lines 7140–7143). A flow-out point at a window time is a window survivor of `S` with
`u' = 0`.

*Why true.* As at `n = 4`: the time link gives `u'(x) = yinf(q') = 0`; the worldline of `q'`
meets `-5/8` in `S` (covering of (ii-a), `c(q, -1/2) = c₀(q₀, -1/2)`), and the window chart of
that point carries `x` by worldline uniqueness. Dimension-free; `n = 2`: the level clause is
empty. *`n = 4` status.* OPEN. *Size.* 250–400. -/
def CentredWindowLevelFlowOutSurvivorStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      x ∈ windowLevelFlowOutGen c hq q yinf →
      x ∈ windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ∧ ∀ a, u' a x = 0

/-! ## The proved glues -/

/-- **(AC-L-Gen) over (AC-L-i-Gen) and (AC-L-ii-Gen)** (port of
`centredWindowLevelSurvivorClosed_of_children`): a window point in the closure of the level
survivors is, by openness of the window region, in the closure of the level survivors at window
times, hence (ii) of the flow-out; by (i) it is in the flow-out; by (ii) it is a level survivor. -/
theorem centredWindowLevelSurvivorClosedGen_of_children {n : ℕ}
    (h1 : CentredWindowLevelFlowOutClosedStatementGen.{u} E n)
    (h2 : CentredWindowLevelFlowOutIdentStatementGen.{u} E n) :
    CentredWindowLevelSurvivorClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't _ hw'cl
  have hI := h2 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  set W : Set R.flow.SpaceTime := {x | (x.time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)} with hW
  have hWo : IsOpen W := isOpen_Ioo.preimage R.flow.continuous_time
  have hsub : W ∩ Subtype.val '' (windowSurvivorSetGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ∩
      {x | ∀ a, u' a x = 0}) ⊆ Subtype.val '' windowLevelFlowOutGen c hq q yinf := by
    rintro _ ⟨hxW, x, hx', rfl⟩
    exact ⟨x, (hI x hxW).1 hx', rfl⟩
  have hcl' : (w' : R.flow.SpaceTime) ∈
      closure (Subtype.val '' windowLevelFlowOutGen c hq q yinf) :=
    closure_mono hsub (hWo.inter_closure ⟨hw't, hw'cl⟩)
  exact ((hI w' hw't).2 (h1 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hcl')).1

/-- **(AC-L-i-Gen) over (AC-L-i-a-Gen) and (AC-L-i-b-Gen)** (port of
`centredWindowLevelFlowOutClosed_of_children`): (i-b), then (i-a). -/
theorem centredWindowLevelFlowOutClosedGen_of_children {n : ℕ}
    (ha : CentredWindowLevelFlowOutSliceClosedStatementGen.{u} E n)
    (hb : CentredWindowLevelFlowOutTimeSliceStatementGen.{u} E n) :
    CentredWindowLevelFlowOutClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  exact ha hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't
    (hb hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl)

/-- **(AC-L-ii-Gen) over (AC-L-ii-a-Gen) and (AC-L-ii-b-Gen)** (port of
`centredWindowLevelFlowOutIdent_of_children`). -/
theorem centredWindowLevelFlowOutIdentGen_of_children {n : ℕ}
    (ha : CentredWindowLevelSurvivorReachStatementGen.{u} E n)
    (hb : CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n) :
    CentredWindowLevelFlowOutIdentStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS x hxt
  have hA := ha hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS x hxt
  exact ⟨fun hx' => hA hx'.1 hx'.2,
    hb hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS x hxt⟩

/-! ## (AC-L-i-b-Gen), proved -/

/-- **(AC-L-i-b-Gen) proved** (port of `centredWindowLevelFlowOutTimeSlice`). Take a chart `c_w`
through `w'` over `(τ - d, τ + d)`; a flow-out point `x = c'(β, s)` near `w'` comes from `q' ∈ Σ⁰`;
the chart `c''` of `hsurv` for `q'` at a time `t₀ < τ - d` carries `x` (worldline uniqueness
against `c'`) and then `c_w(b, τ)` (against `c_w`), a flow-out point at time `τ` near `w'`. -/
theorem centredWindowLevelFlowOutTimeSliceGen {n : ℕ} :
    CentredWindowLevelFlowOutTimeSliceStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y s p B δ D h Y hent φ R C hlim _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q
    hq yinf _ hint _ _ _ _ _ _ hsurv Lc _ ψ _ yS _ _ _ ξ _ u' Ψ _ _ w' hw't hw'cl
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  set τw : ℝ := ((w' : R.flow.SpaceTime).time : ℝ) with hτw
  -- the chart `c_w` at `w'`
  obtain ⟨cw, hcwn, ⟨bw, sw⟩, hw⟩ := w'.2
  have hswτ : (sw : ℝ) = τw := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hw
  have hcwN : cw.times ∈ 𝓝 τw := by
    have hRt : R.times ∈ 𝓝 τw := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (show τw < 0 by linarith [hw't.2])
    rw [nhdsWithin_eq_nhds.2 hRt] at hcwn
    exact hcwn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcwN
  rw [Real.ball_eq_Ioo] at hball
  set t₀ : ℝ := (τw + -3 / 4) / 2 with ht₀
  have ht₀l : -3 / 4 < t₀ := by rw [ht₀]; linarith [hw't.1]
  have ht₀r : t₀ < τw := by rw [ht₀]; linarith [hw't.1]
  set d : ℝ := min ε (min (τw - t₀) (-1 / 2 - τw)) with hd
  have hd0 : 0 < d := lt_min hε (lt_min (by linarith) (by linarith [hw't.2]))
  have hdε : d ≤ ε := min_le_left _ _
  have hdt : d ≤ τw - t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : d ≤ -1 / 2 - τw := (min_le_right _ _).trans (min_le_right _ _)
  set V : Set ℝ := Ioo (τw - d) (τw + d) with hV
  have hVcw : V ⊆ cw.times := fun s hs =>
    hball ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hVt : V ⊆ Ioo t₀ (-1 / 2) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hτV : τw ∈ V := ⟨by linarith, by linarith⟩
  rw [mem_closure_iff]
  intro o ho hwo
  set U : Set cw.Carrier := {b | cw.toSpaceTime (b, sw) ∈ o} with hU
  have hUo : IsOpen U :=
    ho.preimage (cw.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hTo : IsOpen {s : cw.times | (s : ℝ) ∈ V} := isOpen_Ioo.preimage continuous_subtype_val
  have hWo : IsOpen (cw.toSpaceTime '' (U ×ˢ {s : cw.times | (s : ℝ) ∈ V})) :=
    cw.isOpenEmbedding_toSpaceTime.isOpenMap _ (hUo.prod hTo)
  have hwW : (w' : R.flow.SpaceTime) ∈ cw.toSpaceTime '' (U ×ˢ {s : cw.times | (s : ℝ) ∈ V}) :=
    ⟨(bw, sw), ⟨show cw.toSpaceTime (bw, sw) ∈ o from hw ▸ hwo, show (sw : ℝ) ∈ V from
      hswτ ▸ hτV⟩, hw⟩
  obtain ⟨_, ⟨⟨bk, sk⟩, ⟨hbU, hsV⟩, hk⟩, x, ⟨_, c', β, τ, h₁, q', hsub, hcx, hend, hq'c, hq'0⟩,
    rfl⟩ := mem_closure_iff.1 hw'cl _ hWo hwW
  have hτsk : (τ : ℝ) = sk := by
    have h1 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hcx
    have h2 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hk
    simp only [RegularChart.toSpaceTime_time] at h1 h2
    exact h1.trans h2.symm
  have hsV' : (τ : ℝ) ∈ V := hτsk ▸ hsV
  have hτt := hVt hsV'
  -- the chart of `hsurv` for `q'` at the time `t₀`
  obtain ⟨c'', q'', h₁'', -, hsub'', hend''⟩ :=
    hsurv q' hq'0 t₀ ⟨ht₀l, by linarith⟩
  rw [uIcc_of_le (by linarith)] at hsub''
  rw [uIcc_of_le hτt.2.le] at hsub
  have h12' : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (β, ⟨-1 / 2, h₁⟩) (hend ▸ hreg q')
  have h12'' : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (q'', ⟨-1 / 2, h₁''⟩) (hend'' ▸ hreg q')
  have hτ' : (τ : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (β, τ) (hcx ▸ x.2)
  have hO'' : Ioo t₀ (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hsub'')
  have hsub₁ : Icc (τ : ℝ) (-1 / 2) ⊆ c''.times :=
    (Icc_subset_Icc hτt.1.le le_rfl).trans hsub''
  -- step 1: `c''(q'', τ) = x`
  have hx'' : c''.toSpaceTime (q'', ⟨τ, hsub₁ ⟨le_rfl, hτt.2.le⟩⟩) = x := by
    have := regularChart_worldline_eq_of_eq hTI c'' c' hsub₁ hsub (hO'' hτt) h12'' hτ' h12'
      (s₀ := -1 / 2) (s₁ := τ) (p := q'') (q := β) ⟨hτt.2.le, le_rfl⟩ ⟨le_rfl, hτt.2.le⟩
      (hend''.trans hend.symm)
    exact this.trans hcx
  -- step 2: `c''(q'', τw) = c_w(bk, τw)`
  have hJ : uIcc (τ : ℝ) τw ⊆ V := ordConnected_Ioo.uIcc_subset hsV' hτV
  have hJcw : Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) ⊆ cw.times := hJ.trans hVcw
  have hJ'' : Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) ⊆ c''.times :=
    hJ.trans (hVt.trans (Ioo_subset_Icc_self.trans hsub''))
  have hOcw : V ⊆ cw.openTimes := regularChart_Ioo_subset_openTimes cw hVcw
  have hmin : min (τ : ℝ) τw ∈ V := hJ ⟨le_rfl, min_le_max⟩
  have hmax : max (τ : ℝ) τw ∈ V := hJ ⟨min_le_max, le_rfl⟩
  have hτJ : (τ : ℝ) ∈ Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hτwJ : τw ∈ Icc (min (τ : ℝ) τw) (max (τ : ℝ) τw) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hP : c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩) = cw.toSpaceTime (bk, ⟨τw, hJcw hτwJ⟩) := by
    refine regularChart_worldline_eq_of_eq hTI c'' cw hJ'' hJcw (hO'' (hVt hmin))
      (hO'' (hVt hmax)) (hOcw hmin) (hOcw hmax) hτJ hτwJ ?_
    refine hx''.trans (hk.symm.trans ?_)
    congr 2
    exact Subtype.ext hτsk.symm
  have hskw : (⟨τw, hJcw hτwJ⟩ : cw.times) = sw := Subtype.ext hswτ.symm
  have hPreg : R.flow.IsRegularPoint (c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩)) := by
    rw [hP]
    exact cw.isRegularPoint _ hcwn
  refine ⟨_, ?_, ⟨c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩), hPreg⟩,
    ⟨⟨hw't, c'', q'', ⟨τw, hJ'' hτwJ⟩, h₁'', q', ?_, rfl, hend'', hq'c, hq'0⟩, Subtype.ext rfl⟩,
    rfl⟩
  · change c''.toSpaceTime (q'', ⟨τw, hJ'' hτwJ⟩) ∈ o
    rw [hP, hskw]
    exact hbU
  · rw [uIcc_of_le hw't.2.le]
    exact (Icc_subset_Icc ht₀r.le le_rfl).trans hsub''

/-! ## (AC-L-i-a-Gen) over (AC-L-i-a-1-Gen) -/

/-- A regular point `w` in the closure of every open set around `y` equals `y` (the natural
topology is `R₁`, and a regular point is inseparable only from itself). Same proof as the
untracked `n = 4` helper `eq_of_forall_isOpen_mem_closure_of_isRegularPoint`. -/
theorem regularPoint_eq_of_forall_isOpen_mem_closure {I : Set ℝ} {F : MetricFlow.{u} I}
    {w y : F.SpaceTime} (hw : F.IsRegularPoint w)
    (h : ∀ O : Set F.SpaceTime, IsOpen O → y ∈ O → w ∈ closure O) : w = y := by
  by_contra hne
  have hins : ¬ Inseparable y w := fun h' => hne (hw.eq_of_inseparable h'.symm).symm
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.disjoint_iff.1
    (disjoint_nhds_nhds_iff_not_inseparable.2 hins)
  obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.1 hU
  obtain ⟨z, hzV, hzO⟩ := mem_closure_iff_nhds.1 (h O hO hyO) V hV
  exact Set.disjoint_left.1 hUV (hOU hzO) hzV

/-- **(AC-L-i-a-Gen) over (AC-L-i-a-1-Gen)** (port of
`centredWindowLevelFlowOutSliceClosed_of_children`). `hfib` makes
`K = {yinf = 0} ∩ closure (B(q, r)) ∩ [q]` compact; a finite-subcover argument gives `q∞ ∈ K`
such that `w'` is in the closure of the time-`τ` worldline points of base points near `q∞`.
`hsurv` at `q∞` and a time `t₀ < τ` gives a chart `c''` over `[t₀, -1/2]`; worldline uniqueness
(`regularChart_worldline_eq_of_eq`, transitions time independent by `H`-concentration, the
approximating points regular) and the open embedding of `c''` show that every open set around
`y₀ = c''(b∞, τ)` has `w'` in its closure, so `w' = y₀` (`w'` regular). -/
theorem centredWindowLevelFlowOutSliceClosedGen_of_bounded {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n) :
    CentredWindowLevelFlowOutSliceClosedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨r, hr⟩ := hA hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  set τ : ℝ := ((w' : R.flow.SpaceTime).time : ℝ) with hτdef
  -- the time-`τ` regular worldline points of base points in `U`
  let S : Set c.Carrier → Set R.flow.SpaceTime := fun U =>
    {x | ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (hτ : τ ∈ c'.times)
      (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (q' : c.Carrier), q' ∈ U ∧
      uIcc τ (-1 / 2) ⊆ c'.times ∧ R.flow.IsRegularPoint (c'.toSpaceTime (b, ⟨τ, hτ⟩)) ∧
      c'.toSpaceTime (b, ⟨τ, hτ⟩) = x ∧
      c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)}
  let K : Set c.Carrier := ({q' | ∀ a, yinf a q' = 0} ∩
    closure (riemannianBallOf (c.metric (-1 / 2)) q r)) ∩ connectedComponent q
  have hK : IsCompact K := (hfib r).inter_right isClosed_connectedComponent
  -- a base point `q∞ ∈ K` all of whose neighbourhoods see `w'`
  have hstep : ∃ qi ∈ K, ∀ U ∈ 𝓝 qi, (w' : R.flow.SpaceTime) ∈ closure (S U) := by
    by_contra hcon
    push Not at hcon
    choose! U hU hwU using hcon
    obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U hU
    have hV : (⋂ x ∈ t, (closure (S (U x)))ᶜ) ∈ 𝓝 (w' : R.flow.SpaceTime) :=
      (Filter.biInter_finset_mem t).2 fun x hx =>
        isClosed_closure.isOpen_compl.mem_nhds (hwU x (htK x hx))
    obtain ⟨c', b, hτ, h₁, q', hsub, hregb, hV', heq, hcomp, hlev, hball⟩ := hr _ hV
    obtain ⟨x, hxt, hqx⟩ := mem_iUnion₂.1 (hcov ⟨⟨hlev, hball⟩, hcomp⟩)
    exact mem_iInter₂.1 hV' x hxt
      (subset_closure ⟨c', b, hτ, h₁, q', hqx, hsub, hregb, rfl, heq⟩)
  obtain ⟨qi, ⟨⟨hlevi, -⟩, hcompi⟩, hqi⟩ := hstep
  set t₀ : ℝ := (τ + -3 / 4) / 2 with ht₀
  have ht₀l : -3 / 4 < t₀ := by rw [ht₀]; linarith [hw't.1]
  have ht₀r : t₀ < τ := by rw [ht₀]; linarith [hw't.1]
  obtain ⟨c'', bi, h₁'', -, huIcc'', heq''⟩ :=
    hsurv qi hlevi t₀ ⟨ht₀l, by linarith [hw't.2]⟩
  rw [uIcc_of_le (by linarith [hw't.2])] at huIcc''
  have hIcc'' : Icc τ (-1 / 2) ⊆ c''.times := (Icc_subset_Icc ht₀r.le le_rfl).trans huIcc''
  have hτ'' : τ ∈ c''.times := hIcc'' ⟨le_rfl, hw't.2.le⟩
  have hτo'' : τ ∈ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans huIcc'') ⟨ht₀r, hw't.2⟩
  have h12o'' : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (bi, ⟨-1 / 2, h₁''⟩) (heq'' ▸ hreg qi)
  -- every open set around `y₀ = c''(bi, τ)` has `w'` in its closure
  have hclos : ∀ O : Set R.flow.SpaceTime, IsOpen O →
      c''.toSpaceTime (bi, ⟨τ, hτ''⟩) ∈ O → (w' : R.flow.SpaceTime) ∈ closure O := by
    intro O hO hyO
    let P : Set c''.Carrier := (fun b => c''.toSpaceTime (b, ⟨τ, hτ''⟩)) ⁻¹' O
    have hPo : IsOpen P := hO.preimage
      (c''.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _))
    let G : Set R.flow.SpaceTime := c''.toSpaceTime '' (P ×ˢ univ)
    have hGo : IsOpen G := c''.isOpenEmbedding_toSpaceTime.isOpenMap _ (hPo.prod isOpen_univ)
    let U : Set c.Carrier := (fun q' => c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) ⁻¹' G
    have hUo : IsOpen U := hGo.preimage
      (c.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _))
    have hqU : qi ∈ U := ⟨(bi, ⟨-1 / 2, h₁''⟩), ⟨hyO, trivial⟩, heq''⟩
    refine closure_mono ?_ (hqi U (hUo.mem_nhds hqU))
    rintro x ⟨c', b, hτ, h₁, q', ⟨⟨b'', σ⟩, ⟨hb''P, -⟩, hb''⟩, hsub, hregb, rfl, heq⟩
    obtain ⟨σ, hσmem⟩ := σ
    have hσ : σ = -1 / 2 := by
      simpa using congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hb''
    subst hσ
    rw [uIcc_of_le hw't.2.le] at hsub
    have hτo' : τ ∈ c'.openTimes :=
      RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨τ, hτ⟩) hregb
    have h12o' : (-1 / 2 : ℝ) ∈ c'.openTimes :=
      RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (heq ▸ hreg q')
    have hagree : c'.toSpaceTime (b, ⟨τ, hτ⟩) = c''.toSpaceTime (b'', ⟨τ, hτ''⟩) :=
      regularChart_worldline_eq_of_eq hTI c' c'' hsub hIcc'' hτo' h12o' hτo'' h12o''
        (p := b) (q := b'') (s₀ := -1 / 2) (s₁ := τ) ⟨hw't.2.le, le_rfl⟩ ⟨le_rfl, hw't.2.le⟩
        (heq.trans hb''.symm)
    rw [hagree]
    exact hb''P
  have hw : (w' : R.flow.SpaceTime) = c''.toSpaceTime (bi, ⟨τ, hτ''⟩) :=
    regularPoint_eq_of_forall_isOpen_mem_closure w'.2 hclos
  refine ⟨hw't, c'', bi, ⟨τ, hτ''⟩, h₁'', qi, ?_, hw.symm, heq'', hcompi, hlevi⟩
  rw [uIcc_of_le hw't.2.le]
  exact hIcc''

/-! ## Assemblies -/

/-- **(AC-L-i-Gen) over (AC-L-i-a-1-Gen) alone**, with (AC-L-i-b-Gen) proved. -/
theorem centredWindowLevelFlowOutClosedGen_of_bounded {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n) :
    CentredWindowLevelFlowOutClosedStatementGen.{u} E n :=
  centredWindowLevelFlowOutClosedGen_of_children
    (centredWindowLevelFlowOutSliceClosedGen_of_bounded hA) centredWindowLevelFlowOutTimeSliceGen

/-- **(AC-L-Gen) over the three open leaves** (i-a-1-Gen) SliceBounded, (ii-a-Gen)
SurvivorReach, (ii-b-Gen) FlowOutSurvivor. -/
theorem centredWindowLevelSurvivorClosedGen_of_leaves {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n)
    (hR : CentredWindowLevelSurvivorReachStatementGen.{u} E n)
    (hU : CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n) :
    CentredWindowLevelSurvivorClosedStatementGen.{u} E n :=
  centredWindowLevelSurvivorClosedGen_of_children (centredWindowLevelFlowOutClosedGen_of_bounded hA)
    (centredWindowLevelFlowOutIdentGen_of_children hR hU)

/-- **(κ4-Gen) over the three open leaves**, through
`centredLimitWindowLevelSurvivalGen_of_levelClosed` (J340). -/
theorem centredLimitWindowLevelSurvivalGen_of_leaves {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n)
    (hR : CentredWindowLevelSurvivorReachStatementGen.{u} E n)
    (hU : CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_levelClosed
    (centredWindowLevelSurvivorClosedGen_of_leaves hA hR hU)

end RicciFlow.Bamler.Structure
