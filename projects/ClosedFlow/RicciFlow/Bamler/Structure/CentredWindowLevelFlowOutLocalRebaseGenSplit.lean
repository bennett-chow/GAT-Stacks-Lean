/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutSliceBoundedGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit

/-! # (SB-A-Gen) local re-basing over the level-point lift and the time link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (SB-A) `CentredWindowLevelFlowOutLocalRebaseStatementGen E n`
(`CentredWindowLevelFlowOutSliceBoundedGenSplit.lean`), job J372.

`centredWindowLevelFlowOutLocalRebaseGen_of_children` proves (SB-A) over

* (SB-2) `CentredWindowLevelSegmentLiftStatementGen`: (SB-A) with the time-`τ` flow-out point
  `x ∈ U` replaced by any regular time-`τ` point `x ∈ U` on the level set `{u' = 0}` (the lift of
  the level segment `[x₀, x]` from `q₀` reaches every level point of `U`, not only flow-out
  points); and
* (SR-3-Gen) `CentredWindowTimeLinkStatementGen` (J362, `CentredWindowLevelSurvivorReachGenSplit`,
  taken as a hypothesis, not restated): a time-`τ` flow-out point `x = c'(b, τ)` with
  `c'(b, -1/2) = c(q', -1/2)`, `yinf(q') = 0`, has `u'(x) = yinf(q') = 0`.

(SB-1) `CentredWindowLevelLocalSectionStatementGen` is the first step of the proof of (SB-2)
(local section of `F_τ` with small displacement near each level point); it is stated here for the
next batch and not consumed by the glue.

`centredLimitWindowLevelSurvivalGen_of_segmentLift` gives (κ4-Gen) over (SB-2), (SR-1-Gen),
(SR-2-Gen), the shared time link (SR-3-Gen) and (ii-b-Gen) FlowOutSurvivor.

## Refutation pass

* (SB-2) is what the paper's lift proves: `U` is chosen with time-`τ` part inside a small flat
  ball of `ℛ_τ` around `w'` (diameter `< 1`) in which `{u' = 0}` is convex (`Hess u' = 0`,
  `IsPastSpacetimeSplittingGen.identities`); the level segment `[x₀, x]` lies in `{u' = 0}` for
  any level `x`, flow-out or not, and its lift from `q₀` (continuation: (SB-1) for openness,
  `hfib` compactness of `{yinf = 0} ∩ closure B(q, d(q, q₀) + 1)` and `hsurv` survival of the
  limit point for closedness) ends at `q'` with `F_τ(q') = x`, `d(q₀, q') ≤ length < 1`.
  `hfib` is kept; the toy `Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean` breaks only the
  grandparent's closure step, not (SB-A) or (SB-2).
* (SB-1) needs no `hfib`: `F_τ` is a local isometry of `2`-manifolds (`hRm`: `Ric = 0` before
  `-1/2`, so worldlines are slice isometries; chart dimension is `n` at `F_τ(q*)` since that
  chart shares the point `c(q*, -1/2)` with `c`), hence open; its image of `Σ⁰ ∩ B(q*, ε)` contains
  a neighbourhood of `F_τ(q*)` in `{u' = 0} ∩ ℛ_τ`; a point `q'` at finite distance from `q*` is in
  the component of `q*`.
* `n = 2` (`Fin 0`): the level conditions are empty, `F_τ : [q] → ℛ_τ` is a local isometry of
  surfaces; both children keep their content.
* No use of `hLim`, CSR, curvature decay, `hstar`, `NashRowOriginalRadius*`.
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

/-- **Child (SB-1 of (SB-A)): local section of `F_τ` near a level point** (Bamler III lines
7137–7143). Under the binders of (SB-A): for a window time `τ`, a level point `q*` of the
component of `q` and a chart worldline `c*` over `[τ, -1/2]` from `F_τ(q*) = c*(b*, τ)` to
`c(q*, -1/2)`, and every `ε > 0`, some neighbourhood `V` of `F_τ(q*)` has the property that every
regular time-`τ` point `x ∈ V` with `u'(x) = 0` is the time-`τ` point of a chart worldline over
`[τ, -1/2]` from a level point `q'` of the component of `q` with `q' ∈ B_{g(-1/2)}(q*, ε)`.

*TeX.* `F_τ : Σ⁰ → {u' = 0} ∩ ℛ_τ` is a local isometry, hence a local diffeomorphism.

*Why true.* `Rm = 0` before `-1/2` (`hRm`) makes the worldline flow an isometry of slices; the
chart at `F_τ(q*)` has dimension `n` (it shares a point with `c`), `{u' = 0}` has dimension `2`
there (`identities`: orthonormal `∇u'`), as does `Σ⁰`; so `F_τ` is open near `q*`, and its image
of `Σ⁰ ∩ B(q*, ε)` contains a neighbourhood of `F_τ(q*)` in the level set; the worldline of `q'`
(from `hsurv`) ends at `x`. Finite distance puts `q'` in the component of `q*`. No `hfib`.
*Size.* 120–180 (reuse `windowChartMetricConstancyGen`, `centredLimitWindowFiberStepLocalGen`,
`windowLinkWorldline`, `sliceChartEDistLe`, `riemannianUniformBall`). -/
def CentredWindowLevelLocalSectionStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ τ : ℝ, τ ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
    ∀ qs : c.Carrier, qs ∈ connectedComponent q → (∀ a, yinf a qs = 0) →
    ∀ (cs : R.flow.RegularChart) (bs : cs.Carrier) (hτs : τ ∈ cs.times)
      (h₁s : (-1 / 2 : ℝ) ∈ cs.times), uIcc τ (-1 / 2) ⊆ cs.times →
      cs.toSpaceTime (bs, ⟨-1 / 2, h₁s⟩) = c.toSpaceTime (qs, ⟨-1 / 2, hq⟩) →
    ∀ ε : ℝ, 0 < ε →
      ∃ V ∈ 𝓝 (cs.toSpaceTime (bs, ⟨τ, hτs⟩)), ∀ x : R.flow.regularPart,
        (x : R.flow.SpaceTime) ∈ V → ((x : R.flow.SpaceTime).time : ℝ) = τ →
        (∀ a, u' a (x : R.flow.SpaceTime) = 0) →
        ∃ (c' : R.flow.RegularChart) (b : c'.Carrier) (hτ : τ ∈ c'.times)
          (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (q' : c.Carrier),
          uIcc τ (-1 / 2) ⊆ c'.times ∧ c'.toSpaceTime (b, ⟨τ, hτ⟩) = x ∧
          c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
          q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
          q' ∈ riemannianBallOf (c.metric (-1 / 2)) qs ε

/-- **Child (SB-2 of (SB-A)): lifting level segments near `w'`** (Bamler III lines 7137–7143).
Under the binders of (SB-A): some neighbourhood `U` of `w'` is such that, for every time-`τ`
flow-out point `x₀ ∈ U` with chart witnesses `c₁, b₁` and base point `q₀`, every regular
time-`τ` point `x ∈ U` with `u'(x) = 0` is the time-`τ` point of a chart worldline over
`[τ, -1/2]` from a level point `q'` of the component of `q` with `q' ∈ B_{g(-1/2)}(q₀, 1)`.

*TeX.* Lift the level segment `[x₀, x] ⊆ {u' = 0} ∩ ℛ_τ ∩ U` through `F_τ` from `q₀`.

*Why true.* Take `U` with time-`τ` part in a flat ball of `ℛ_τ` around `w'` of diameter `< 1`
in which `{u' = 0}` is convex. The maximal lift of `[x₀, x]` from `q₀` is open by (SB-1); it has
length `< 1`, so it stays in `{yinf = 0} ∩ closure B(q, d(q, q₀) + 1)`, compact by `hfib`; its
limit point is a level point of `[q]` (closure of a connected path), survives by `hsurv`, and
(SB-1) there extends the lift; so the lift reaches `x`. *Size.* 200–280 (continuation argument
on `[0, 1]` over (SB-1)). -/
def CentredWindowLevelSegmentLiftStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      ∃ U ∈ 𝓝 (w' : R.flow.SpaceTime), ∀ (x₀ : R.flow.regularPart) (c₁ : R.flow.RegularChart)
        (b₁ : c₁.Carrier) (τ₁ : c₁.times) (h₁₁ : (-1 / 2 : ℝ) ∈ c₁.times) (q₀ : c.Carrier),
        (x₀ : R.flow.SpaceTime) ∈ U →
        (x₀ : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
        uIcc (τ₁ : ℝ) (-1 / 2) ⊆ c₁.times → c₁.toSpaceTime (b₁, τ₁) = x₀ →
        c₁.toSpaceTime (b₁, ⟨-1 / 2, h₁₁⟩) = c.toSpaceTime (q₀, ⟨-1 / 2, hq⟩) →
        q₀ ∈ connectedComponent q → (∀ a, yinf a q₀ = 0) →
        ∀ x : R.flow.regularPart, (x : R.flow.SpaceTime) ∈ U →
          (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
          (∀ a, u' a (x : R.flow.SpaceTime) = 0) →
          ∃ (c' : R.flow.RegularChart) (b : c'.Carrier)
            (hτ : ((w' : R.flow.SpaceTime).time : ℝ) ∈ c'.times)
            (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (q' : c.Carrier),
            uIcc ((w' : R.flow.SpaceTime).time : ℝ) (-1 / 2) ⊆ c'.times ∧
            c'.toSpaceTime (b, ⟨_, hτ⟩) = x ∧
            c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
            q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
            q' ∈ riemannianBallOf (c.metric (-1 / 2)) q₀ 1

/-- **(SB-A) over (SB-2) and the time link (SR-3-Gen)** (Bamler III lines 7137–7143). A
time-`τ` flow-out point lies on `{u' = 0}` by the time link, so (SB-2) re-bases it. -/
theorem centredWindowLevelFlowOutLocalRebaseGen_of_children {n : ℕ}
    (hL : CentredWindowLevelSegmentLiftStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelFlowOutLocalRebaseStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨U, hU, hreb⟩ := hL hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  refine ⟨U, hU, fun x₀ c₁ b₁ τ₁ h₁₁ p₀ hx₀U hx₀t hI₁ hb₁ hbase₁ hcc₁ hlev₁ x hxfo hxU hxt =>
    hreb x₀ c₁ b₁ τ₁ h₁₁ p₀ hx₀U hx₀t hI₁ hb₁ hbase₁ hcc₁ hlev₁ x hxU hxt ?_⟩
  obtain ⟨hxw, c'', b, τ, h₁, q', hI, hb, hbase, -, hlev⟩ := hxfo
  have hτw : (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := by
    rw [← hb] at hxw
    exact hxw
  rw [uIcc_of_le hτw.2.le] at hI
  intro a
  rw [← hb]
  exact (hT hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' c'' b τ τ.2 h₁ hτw hI hbase a).trans (hlev a)

/-- **(κ4-Gen) over (SB-2), (SR-1-Gen), (SR-2-Gen), the time link (SR-3-Gen) and (ii-b-Gen)**,
through `centredLimitWindowLevelSurvivalGen_of_rebase` (J361) and
`centredWindowLevelSurvivorReachGen_of_children` (J362); the time link is shared. -/
theorem centredLimitWindowLevelSurvivalGen_of_segmentLift {n : ℕ}
    (hL : CentredWindowLevelSegmentLiftStatementGen.{u} E n)
    (h1 : CentredWindowLevelSliceConnectedStatementGen.{u} E n)
    (h2 : CentredWindowLevelSliceReachClopenStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n)
    (hU : CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_rebase
    (centredWindowLevelFlowOutLocalRebaseGen_of_children hL hT)
    (centredWindowLevelSurvivorReachGen_of_children h1 h2 hT) hU

end RicciFlow.Bamler.Structure
