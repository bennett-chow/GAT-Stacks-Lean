/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberOriginGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLevelNbhdSurvivalChildren
import RicciFlow.Bamler.Structure.CentredPastWindowCoordBoundGenPort
import RicciFlow.Bamler.Structure.Thm1550SliceChartBumpProof
import RicciFlow.Bamler.Structure.CentredBaseRowValIsoGenProof
import RicciFlow.Bamler.Structure.ShiftTransportPointSplit
import RicciFlow.Bamler.Structure.PastSplittingActionAssembly
import RicciFlow.Bamler.Structure.CurvatureDecayGenLinesAssembly

/-! # Child (κ4-Gen) of (α3a′-Gen): the level survival step in dimension `n`, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines 7131
and 7140–7144. Target: (κ4-Gen) `CentredLimitWindowLevelSurvivalStatementGen E n`
(`CentredLimitWindowFiberOriginGenSplit.lean`), job J334.

## The `n = 4` chain, ported

* (κ4) ⇐ (κ4a) + (κ4b): `centredLimitWindowLevelSurvival_of_children`
  (`CentredLimitWindowLevelSurvivalChildren.lean:223`); here
  `centredLimitWindowLevelSurvivalGen_of_children`.
* (κ4b) proved (`centredLimitWindowLevelMembership`); here (κ4b-Gen)
  `centredLimitWindowLevelMembershipGen`, proved (chart topology and uniqueness of worldlines
  only; `4 ↦ n`).
* (κ4a) ⇐ (κ4a-i) with the generic gluing `exists_regularChart_Ioc_of_nbhd_survival`
  (`centredLimitWindowLevelChart_of_children`); here `centredLimitWindowLevelChartGen_of_children`.
* (κ4a-i) ⇐ (A) with the generic point survival `exists_regularChart_uIcc_of_chart_survival`
  (`centredLimitWindowLevelNbhdSurvival_of_children`); here
  `centredLimitWindowLevelNbhdSurvivalGen_of_children`.
* (A) ⇐ (A-closed) ⇐ G1 + AC-T + AC-L at `n = 4`
  (`CentredLimitWindowComponentSurvivalChildren.lean`,
  `CentredLimitWindowComponentClosedSplitting.lean:176`): NOT ported here; the open child of this
  file is (A-Gen) `CentredLimitWindowComponentSurvivalStatementGen`, to be split next along that
  chain with G1 taken as `CentredLimitSpacetimeSplittingStatementGen`.

So (κ4-Gen) ⇐ (A-Gen) alone: `centredLimitWindowLevelSurvivalGen_of_componentSurvival`.

## Status of G1-Gen

`centredLimitSpacetimeSplittingGen_of_parabolicShiftRegularIff`: (G1-Gen)
`CentredLimitSpacetimeSplittingStatementGen E n` rests on (RI-3) `ParabolicShiftRegularIffStatement`
alone (a time-shift regularity statement for metric flows; no `hLim`, no
`CanonicalSplittingRegularity`, no curvature decay), via (S1′-Gen) ⇐ (W-Gen) proved, (S2′-Gen) ⇐
Theorem 15.50 (v) proved + (a′-Gen) + (b-lines-Gen) proved, (S3′-Gen) proved, and (a′-Gen) ⇐
`BasePastRegularIff` (⇐ RI-3) + `ShiftTransportPoint` (proved). So taking G1-Gen as an input of
the (A-Gen) split is not circular within the curvature-decay spine.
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

/-! ## The status of G1-Gen -/

/-- **(G1-Gen) over (RI-3) alone.** `centredLimitSpacetimeSplittingGen_of_children` with
(S1′-Gen) from the proved (W-Gen) `centredPastWindowTiedLimitGen`, (S2′-Gen) from the proved
Theorem 15.50 (v) `thm1550Completeness`, (a′-Gen) and the proved (b-lines-Gen)
`limitRowTiedLinesOfTieGen`, (S3′-Gen) the proved `pastSplittingActionGen'`, and (a′-Gen) from
`basePastRegularIff_of_shift` and the proved `shiftTransportPoint`. -/
theorem centredLimitSpacetimeSplittingGen_of_parabolicShiftRegularIff {n : ℕ}
    (hRI3 : ParabolicShiftRegularIffStatement.{u}) :
    CentredLimitSpacetimeSplittingStatementGen.{u} E n :=
  centredLimitSpacetimeSplittingGen_of_children
    (centredPastTiedLimitGen'_of_window centredPastWindowTiedLimitGen)
    (centredPastTiedLinesGen'_of_comp_lines thm1550Completeness
      (centredPastBaseChangeTransportGen'_of_regularIff_shiftPoint
        (basePastRegularIff_of_shift hRI3) shiftTransportPoint)
      (limitRowTiedLinesOfTieGen E n (n - 2)))
    pastSplittingActionGen'

/-! ## Children of (κ4-Gen) -/

/-- **Child (κ4a-Gen): one chart over `(-3/4, -1/2]` through a limit level point** (port of
`CentredLimitWindowLevelChartStatement`, Bamler III lines 7131, 7140–7143). The binders of
(κ4-Gen) verbatim. A level point `q'` of `yinf` in the component of `q`, in the closure of the
linked level points, is `c''(b'', -1/2)` for a regular chart `c''` whose times contain
`(-3/4, -1/2]`.

*Why true.* As at `n = 4`: `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ^{n-2}` (line 7131), the singular set near
the window is `ℝ^{n-2}`-invariant of codimension `≥ 4`, hence empty there; the component of
`ℛ_{(-3/4,-1/2)}` through the worldline of `q'` is a constant flat flow, and a neighbourhood
chart glues to one chart over `(-3/4, -1/2 + ε)`. *Paper check.* `n = 2`: `Fin 0`, the level
set is `c`, the limit is smooth near the window; `n = 3`: `ℛ'⁰ × ℝ`. -/
def CentredLimitWindowLevelChartStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
          WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
      ∃ (c'' : R.flow.RegularChart) (b'' : c''.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c''.times),
        Ioc (-3 / 4 : ℝ) (-1 / 2) ⊆ c''.times ∧
        c''.toSpaceTime (b'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)

/-- **Child (κ4b-Gen): the worldline point of the chart lies in `S`** (port of
`CentredLimitWindowLevelMembershipStatement`). The binders of (κ4-Gen) verbatim and a regular
chart `c''` over `(-3/4, -1/2]` through `c(q', -1/2)`; some point of `S` is linked to `q'`
(namely `c''(b'', -5/8)`). Proved below (`centredLimitWindowLevelMembershipGen`). -/
def CentredLimitWindowLevelMembershipStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
          WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
      ∀ (c'' : R.flow.RegularChart) (b'' : c''.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c''.times),
        Ioc (-3 / 4 : ℝ) (-1 / 2) ⊆ c''.times →
        c''.toSpaceTime (b'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∃ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n)

/-- **Child (κ4a-i-Gen): a neighbourhood of a limit level point survives through the window**
(port of `CentredLimitWindowLevelNbhdSurvivalStatement`, Bamler III lines 7131, 7140–7143). The
binders of (κ4-Gen) verbatim. There is an open `U ∋ q'` in `c` such that every `q₁ ∈ U`
survives, at time `-1/2`, back to every `t ∈ (-3/4, -1/2)` on some regular chart over
`[t, -1/2]`. *Why true.* As (κ4a-Gen): the window component through the worldline of `q'` is a
constant flow (line 7140–7143), all of whose points survive the window. Without the product
structure it is false (`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`, `n = 4`). -/
def CentredLimitWindowLevelNbhdSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      q' ∈ closure {q'' : c.Carrier | ∃ x : windowSliceComponentGen R.flow
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t), windowVecGen yS x = 0 ∧
          WindowFiberLinkGen c hq q'' (x : SliceManifold R.flow (-5 / 8) n)} →
      ∃ U : Set c.Carrier, IsOpen U ∧ q' ∈ U ∧ ∀ q₁ ∈ U, ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (b', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)

/-- **Child (A-Gen): every point of the window component survives the window** (port of
`CentredLimitWindowComponentSurvivalStatement`, Bamler III lines 7131, 7140–7144: the component
of `ℛ_{(-3/2,-1)}` meeting the worldline of `x∞` is a constant flow). The binders of (α3a′-Gen)
up to the slice action `Φ`. Every regular point `z` in the connected component, through
`x₀ = c₀(q₀, -5/8)`, of the regular points with times in `(-3/4, -1/2)` lies, for every window
time `t`, on a regular chart over `[t, t(z)]`.

*Why true.* By line 7131, `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ^{n-2}` (`Thm_limit_from_strong_splitting`,
`Prop_eps_reg_codim_2`); the level component `Σ⁰` of `q` is complete (`hfib`) and survives the
window (`hsurv`); `ℛ'⁰ × ℝ^{n-2}` is the component of the window region through the worldline of
`x∞`, a constant flow, every point of which survives the window. False without the product
structure (`Checks/ClaudeC/NbhdSurvivalToyRefute001.lean`, `n = 4`). *Paper check.* `n = 2`
(`Fin 0`): the limit is smooth near the window and the window component is the constant flow
itself; `n = 3`: `ℛ'⁰ × ℝ`. *`n = 4` counterpart.* `CentredLimitWindowComponentSurvivalStatement`,
OPEN, over (A-closed) (`centredLimitWindowComponentSurvival_of_children`) ⇐ G1 + AC-T (proved)
+ AC-L (`centredLimitWindowComponentClosed_of_spacetimeSplitting`). *Next split.* Port that
chain: the survivor set (`windowSurvivorSet`, `4 ↦ n`), (A-open) port, (A-closed-Gen) over
G1-Gen, AC-T-Gen (port of `centredWindowSurvivorTranslate`) and AC-L-Gen. -/
def CentredLimitWindowComponentSurvivalStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ z ∈ connectedComponentIn {z : R.flow.regularPart |
        ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
        ((windowCentrePointGen c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) n) :
          R.flow.regularPart),
      ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
        ∃ (c' : R.flow.RegularChart) (b' : c'.Carrier)
          (h₁ : ((z : R.flow.SpaceTime).time : ℝ) ∈ c'.times),
          uIcc t ((z : R.flow.SpaceTime).time : ℝ) ⊆ c'.times ∧
            c'.toSpaceTime (b', ⟨_, h₁⟩) = z

/-! ## (κ4b-Gen), proved -/

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wlsg_Icc_subset_openTimes {I : Set ℝ} {F : MetricFlow.{u} I}
    (χ : F.RegularChart) {a b : ℝ} (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes)
    (hb : b ∈ χ.openTimes) : Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- An open time interval inside the chart interval consists of relatively open chart times. -/
private theorem wlsg_Ioo_subset_openTimes {I : Set ℝ} {F : MetricFlow.{u} I}
    (χ : F.RegularChart) {a b : ℝ} (hsub : Ioo a b ⊆ χ.times) : Ioo a b ⊆ χ.openTimes :=
  fun _ ht =>
    ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) hsub)⟩

/-- **Child (κ4b-Gen), proved** (port of `centredLimitWindowLevelMembership`, `4 ↦ n`). With
`B` the component of `b''`, the closure clause gives `q''` with `c(q'', -1/2) = c''(b₁, -1/2)`,
`b₁ ∈ B`, linked through `c_l` to `x ∈ S`; uniqueness of worldlines (`H`-concentration) gives
`x = c''(b₁, -5/8)`, and the preconnected set `c''(B, -5/8)` of window points meets `S`, hence
lies in `S`; it contains `c''(b'', -5/8)`, linked to `q'` by `c''`. -/
theorem centredLimitWindowLevelMembershipGen {n : ℕ} :
    CentredLimitWindowLevelMembershipStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y _ p B δ D h Y hent φ R C hlim _ κ _ c₀ q₀ hq₀ hc₀d hc₀t _ κ' _ c q hq
    yinf hcd hint _ _ _ _ _ _ _ Lc _ ψ _ yS _ _ _ Φ _ _ _ _ q' _ _ hcl' c'' b'' h₁ hI hb''
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hIoo : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c''.times := fun t ht => hI ⟨ht.1, ht.2.le⟩
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.times := fun t ht =>
    hI ⟨by linarith [ht.1], ht.2⟩
  have hd'' : c''.dim = n :=
    (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c'' c h₁ hq hb'').trans hcd
  have h58 : (-5 / 8 : ℝ) ∈ c''.openTimes := mem_openTimes_of_window c'' hIoo
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have h12 : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b'', ⟨-1 / 2, h₁⟩) (hb'' ▸ hreg q')
  have hO'' : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.openTimes :=
    wlsg_Icc_subset_openTimes c'' hIcc h58 h12
  have : LocallyConnectedSpace c''.Carrier :=
    ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c''.dim)) (M := c''.Carrier)
  have hBo : IsOpen (connectedComponent b'') := isOpen_connectedComponent
  have hW : IsOpen (c''.toSpaceTime '' (connectedComponent b'' ×ˢ univ)) :=
    c''.isOpenEmbedding_toSpaceTime.isOpenMap _ (hBo.prod isOpen_univ)
  have hf : Continuous fun q₁ : c.Carrier => c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hq'O : q' ∈ (fun q₁ : c.Carrier => c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) ⁻¹'
      (c''.toSpaceTime '' (connectedComponent b'' ×ˢ univ)) :=
    ⟨(b'', ⟨-1 / 2, h₁⟩), ⟨mem_connectedComponent, mem_univ _⟩, hb''⟩
  obtain ⟨q'', ⟨⟨b₁, s⟩, ⟨hb₁, -⟩, hs⟩, x, -, c_l, b_l, hl₁, hl₂, hlI, hl12, hl58⟩ :=
    mem_closure_iff.1 hcl' _ (hW.preimage hf) hq'O
  have hs12 : (s : ℝ) = -1 / 2 := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hs
  obtain rfl : s = ⟨-1 / 2, h₁⟩ := Subtype.ext hs12
  have hlIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hlI
  have hl12' : (-1 / 2 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-1 / 2, hl₁⟩) (hl12 ▸ hreg q'')
  have hl58' : (-5 / 8 : ℝ) ∈ c_l.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c_l (b_l, ⟨-5 / 8, hl₂⟩)
      (hl58 ▸ ((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
  have hOl : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c_l.openTimes :=
    wlsg_Icc_subset_openTimes c_l hlIcc hl58' hl12'
  have hmem12 : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
  have hmem58 : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨le_rfl, by norm_num⟩
  have hx58 : c_l.toSpaceTime (b_l, ⟨-5 / 8, hl₂⟩) = c''.toSpaceTime (b₁, ⟨-5 / 8, h58.1⟩) :=
    RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI c_l c'' hOl hO'' hmem12 hmem58
      (hl12.trans hs.symm)
  set K : Set (SliceManifold R.flow (-5 / 8) n) :=
    c''.toSliceManifold h58 hd'' '' connectedComponent b'' with hK
  have hKc : IsPreconnected K :=
    isPreconnected_connectedComponent.image _
      (c''.continuous_toSliceManifold h58 hd'').continuousOn
  have hKW : K ⊆ windowSlicePointsGen R.flow n := by
    rintro _ ⟨b₂, -, rfl⟩
    exact ⟨c'', b₂, h58.1, hIoo, rfl⟩
  have hxK : (x : SliceManifold R.flow (-5 / 8) n) ∈ K :=
    ⟨b₁, hb₁, SliceManifold.ext (Subtype.ext (hl58.symm.trans hx58).symm)⟩
  have hx'K : c''.toSliceManifold h58 hd'' b'' ∈ K := ⟨b'', mem_connectedComponent, rfl⟩
  have hxS : (x : SliceManifold R.flow (-5 / 8) n) ∈
      connectedComponentIn (windowSlicePointsGen R.flow n)
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t) :=
    x.2
  have hx'S : c''.toSliceManifold h58 hd'' b'' ∈
      connectedComponentIn (windowSlicePointsGen R.flow n)
        (windowCentrePointGen c₀ q₀ hc₀d hc₀t) := by
    rw [connectedComponentIn_eq hxS]
    exact hKc.subset_connectedComponentIn hxK hKW hx'K
  refine ⟨⟨c''.toSliceManifold h58 hd'' b'', hx'S⟩, c'', b'', h₁, h58.1, ?_, hb'', rfl⟩
  rw [uIcc_of_le (by norm_num)]
  exact hIcc

/-! ## The assembly -/

/-- **(κ4-Gen) over (κ4a-Gen) and (κ4b-Gen)** (port of
`centredLimitWindowLevelSurvival_of_children`). -/
theorem centredLimitWindowLevelSurvivalGen_of_children {n : ℕ}
    (ha : CentredLimitWindowLevelChartStatementGen.{u} E n)
    (hb : CentredLimitWindowLevelMembershipStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y sr p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  obtain ⟨c'', b'', h₁, hI, hb''⟩ := ha hP161 hdim hn2 A X y sr p B δ D h Y hent φ R C hlim
    hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib
    hsurv Lc hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  exact hb hP161 hdim hn2 A X y sr p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl' c'' b'' h₁ hI hb''

/-- **(κ4a-Gen) over (κ4a-i-Gen)** (port of `centredLimitWindowLevelChart_of_children`), with
the gluing `exists_regularChart_Ioc_of_nbhd_survival` (generic, proved). -/
theorem centredLimitWindowLevelChartGen_of_children {n : ℕ}
    (hi : CentredLimitWindowLevelNbhdSurvivalStatementGen.{u} E n) :
    CentredLimitWindowLevelChartStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y sr p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  obtain ⟨U, hU, hq'U, hsU⟩ := hi hP161 hdim hn2 A X y sr p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift q' hq' hz' hcl'
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hI : R.times.OrdConnected := by
    rw [hlim.2.1]
    exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hlim.2.1]
    exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  exact exists_regularChart_Ioc_of_nbhd_survival hI hIn hTI c (by norm_num) hint U hU hq'U hsU

/-- **(κ4a-i-Gen) over (A-Gen)** (port of `centredLimitWindowLevelNbhdSurvival_of_children`,
`4 ↦ n`), with the generic point survival `exists_regularChart_uIcc_of_chart_survival`. For `s`
slightly below `-1/2`, the slice `c(comp(q), s)` and the worldline segment `c₀(q₀, [-5/8, s])`
are preconnected sets of window-region points meeting at `c(q, s) = c₀(q₀, s)` (uniqueness of
worldlines), so (A-Gen) applies to every `c(q₁, s)`; times `t ≥ s` are covered by `c`. -/
theorem centredLimitWindowLevelNbhdSurvivalGen_of_children {n : ℕ}
    (hA : CentredLimitWindowComponentSurvivalStatementGen.{u} E n) :
    CentredLimitWindowLevelNbhdSurvivalStatementGen.{u} E n := by
  intro _ hP161 hdim hn2 _ A X y sr p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift q' hq' _ _
  have hcomp := hA hP161 hdim hn2 A X y sr p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hI : R.times.OrdConnected := by
    rw [hlim.2.1]
    exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hlim.2.1]
    exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  rw [Real.ball_eq_Ioo] at hball
  set s : ℝ := -1 / 2 - min (ε / 2) (1 / 16) with hsdef
  have hm1 : min (ε / 2) (1 / 16) ≤ ε / 2 := min_le_left _ _
  have hm2 : min (ε / 2) (1 / 16) ≤ 1 / 16 := min_le_right _ _
  have hm0 : 0 < min (ε / 2) (1 / 16) := lt_min (by linarith) (by norm_num)
  have hsc : Ioo (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times := hball
  have hsI : s ∈ interior c.times :=
    interior_maximal hsc isOpen_Ioo ⟨by linarith, by linarith⟩
  have hsO : s ∈ c.openTimes :=
    ⟨interior_subset hsI, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hsI)⟩
  refine ⟨connectedComponent q, ?_, hq', fun q₁ hq₁ t ht => ?_⟩
  · have : LocallyConnectedSpace c.Carrier :=
      ChartedSpace.locallyConnectedSpace (H := EuclideanSpace ℝ (Fin c.dim)) (M := c.Carrier)
    exact isOpen_connectedComponent
  by_cases hts : s ≤ t
  · refine ⟨c, q₁, hq, fun r hr => hsc ?_, rfl⟩
    rw [uIcc_of_le ht.2.le] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hts' : t < s := not_le.1 hts
  set W : Set R.flow.regularPart :=
    {z | ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)}
  let g : c.Carrier → R.flow.regularPart := fun q₂ =>
    ⟨c.toSpaceTime (q₂, ⟨s, hsO.1⟩), c.isRegularPoint (q₂, ⟨s, hsO.1⟩) hsO.2⟩
  have hg : Continuous g :=
    (c.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  have hc₀I : ∀ τ ∈ Icc (-5 / 8 : ℝ) s, τ ∈ c₀.openTimes := fun τ hτ =>
    wlsg_Ioo_subset_openTimes c₀ hc₀t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let g₀ : Icc (-5 / 8 : ℝ) s → R.flow.regularPart := fun τ =>
    ⟨c₀.toSpaceTime (q₀, ⟨τ, (hc₀I τ τ.2).1⟩), c₀.isRegularPoint _ (hc₀I τ τ.2).2⟩
  have hg₀ : Continuous g₀ :=
    (c₀.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hs58 : (-5 / 8 : ℝ) ≤ s := by linarith
  have hK₀ : IsPreconnected (range g₀) := by
    have : PreconnectedSpace (Icc (-5 / 8 : ℝ) s) := Subtype.preconnectedSpace isPreconnected_Icc
    exact isPreconnected_range hg₀
  have hK : IsPreconnected (g '' connectedComponent q) :=
    isPreconnected_connectedComponent.image _ hg.continuousOn
  have hcIcc : Icc s (-1 / 2) ⊆ c.openTimes :=
    fun τ hτ => wlsg_Ioo_subset_openTimes c hsc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hc₀Icc : Icc s (-1 / 2) ⊆ c₀.openTimes :=
    fun τ hτ => wlsg_Ioo_subset_openTimes c₀ hc₀t ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hqs : c.toSpaceTime (q, ⟨s, hsO.1⟩) = c₀.toSpaceTime (q₀, ⟨s, (hc₀Icc ⟨le_rfl,
      by linarith⟩).1⟩) :=
    RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI c c₀ hcIcc hc₀Icc
      ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ hx
  have hcommon : g q = g₀ ⟨s, hs58, le_rfl⟩ := Subtype.ext hqs
  have hpre : IsPreconnected (g '' connectedComponent q ∪ range g₀) :=
    hK.union (g q) ⟨q, mem_connectedComponent, rfl⟩ (hcommon ▸ ⟨⟨s, hs58, le_rfl⟩, rfl⟩) hK₀
  have hW : g '' connectedComponent q ∪ range g₀ ⊆ W := by
    rintro _ (⟨q₂, -, rfl⟩ | ⟨τ, rfl⟩)
    · change s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
      exact ⟨by linarith, by linarith⟩
    · change (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2)
      exact ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩
  have hx₀ : ((windowCentrePointGen c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) n) :
      R.flow.regularPart) = g₀ ⟨-5 / 8, le_rfl, hs58⟩ := rfl
  have hz₁ : g q₁ ∈ connectedComponentIn W
      ((windowCentrePointGen c₀ q₀ hc₀d hc₀t : SliceManifold R.flow (-5 / 8) n) :
        R.flow.regularPart) := by
    rw [hx₀]
    exact hpre.subset_connectedComponentIn (Or.inr ⟨_, rfl⟩) hW (Or.inl ⟨q₁, hq₁, rfl⟩)
  obtain ⟨c', b', h₁, hsub, heq⟩ := hcomp (g q₁) hz₁ ((t + -3 / 4) / 2)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact exists_regularChart_uIcc_of_chart_survival hI hIn hTI c (by linarith) hsI hint q₁ c' b'
    h₁ (by linarith [ht.1]) hsub heq ⟨by linarith [ht.1], ht.2⟩

/-- **(κ4-Gen) over (A-Gen) alone**: (κ4b-Gen) is proved, (κ4a-Gen) ⇐ (κ4a-i-Gen) ⇐ (A-Gen). -/
theorem centredLimitWindowLevelSurvivalGen_of_componentSurvival {n : ℕ}
    (hA : CentredLimitWindowComponentSurvivalStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_children
    (centredLimitWindowLevelChartGen_of_children
      (centredLimitWindowLevelNbhdSurvivalGen_of_children hA))
    centredLimitWindowLevelMembershipGen

end RicciFlow.Bamler.Structure
