/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutSurvivorGenSplit

/-! # Child (M-Gen) of (ii-b-Gen): truth check, split over the level-set component `Σ⁰`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7144 (`Σ⁰_∞` = the component of the LEVEL SET `Σ_∞` through `x_∞`, complete, surviving
until any time of `(-3/2, -1/2)`; `Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}`; the component of `ℛ_{(-3/2,-1)}`
meeting the worldline of `x_∞` is the constant flow `ℛ'⁰ × ℝ^{n-2}`). Target: the frozen (M-Gen)
`CentredWindowLevelFlowOutMeetStatementGen` (`CentredWindowLevelFlowOutSurvivorGenSplit.lean`,
J364), job J377. Lean times are the paper's halved: window `(-3/4, -1/2)`, survival `(-3/4, -1/4)`.

## Truth check of (M-Gen) (J364's risk)

(M-Gen) quantifies over every level point `q'` of the CARRIER component `comp(q)`, while the
paper's claim (line 7141) is for `Σ⁰ = connectedComponentIn {yinf = 0} q`
(`windowLevelComponentGen`).

* **(M-Gen) is true as stated.** By the paper's conclusion at line 7143, the component of
  `ℛ_{(-3/4,-1/2)}` (Lean times) meeting the worldline of `x_∞` is `ℛ'⁰ × ℝ^{n-2}` with
  `ℛ'⁰_t × {0}` the flow-out of `Σ⁰`. For `t₁ < -1/2` close to `-1/2` (`hint`) the set
  `c(comp(q), t₁)` is connected, regular, and contains `x_∞(t₁)`, so it lies in that component;
  a level point `c(q', t₁)` (`u' = yinf(q') = 0`, time link) lies in `ℛ'⁰_{t₁} × {0}`, i.e. on the
  worldline of some `σ ∈ Σ⁰`, and `c(q', -1/2) = c(σ, -1/2)`. So `comp(q) ∩ {yinf = 0} = Σ⁰` on
  the chart, and the paper's argument for `Σ⁰` applies. Flat check: `comp(q) = U ⊆ ℝⁿ` open,
  `yinf` affine; `hfib` forces every component of `U ∩ P` (`P` the level `2`-plane) to be all of
  `P` (a boundary point of a component is reached by a segment of bounded length, contradicting
  compactness), so `U ∩ P = P = Σ⁰`. No toy can satisfy all binders and fail (M-Gen) unless the
  paper's line 7143 fails.
* **The J364 route is CIRCULAR.** Showing that `c(q', t₁)` survives by "it lies in the window
  component of `x₀`" is (A-Gen) `CentredLimitWindowComponentSurvivalStatementGen`, and
  (A-Gen) ⇐ (AC-L-Gen) ⇐ (AC-L-ii-Gen) ⇐ (ii-b-Gen) ⇐ (M-Gen).
* **A non-circular split exists** (this file): (M-Gen) ⇐ (M′-Gen) + (LC-Gen).
  - (M′-Gen) `CentredWindowLevelComponentMeetStatementGen`: the paper's claim, for `q' ∈ Σ⁰`.
  - (LC-Gen) `CentredWindowLevelCarrierComponentStatementGen`: every level point of `comp(q)` has
    the same point at `-1/2` as a point of `Σ⁰`. Its proof uses the (i)-branch only, through
    (AC-L-i-Gen) `CentredWindowLevelFlowOutClosedStatementGen` (rests on SB-A, J372, and the
    proved TimeSlice), never (A-Gen), (AC-L-Gen), (ii-b-Gen) or (κ4-Gen); see its docstring.
  - Glue `centredWindowLevelFlowOutMeetGen_of_children`, PROVED; (κ4-Gen) over SB-A + SR-1 +
    SR-2 + SR-3 + (M′-Gen) + (LC-Gen): `centredLimitWindowLevelSurvivalGen_of_meetLeaves`, PROVED.
  - `centredWindowLevelComponentMeetGen_of_meet`: (M-Gen) ⇒ (M′-Gen), PROVED, so (M′-Gen) is no
    stronger than the frozen node.

## Route for (κ4-Gen)

Keep the frozen route (`windowLevelFlowOutGen` with `comp(q)`): (AC-L-Gen)'s own statement does
not mention `comp(q)` (closure of level window survivors), and the frozen children SB-A, SR-1,
SR-2, SR-3 (J371–J375) are unchanged; only (M-Gen) is replaced by (M′-Gen) + (LC-Gen). The
sibling route (a flow-out `windowLevelFlowOutGen'` over `Σ⁰`, children AC-L-i′ / AC-L-ii′ / M′)
would also glue to (AC-L-Gen) verbatim (`centredWindowLevelSurvivorClosedGen_of_children` is
formal in the flow-out set), but needs SliceBounded′, SR-2′ and TimeSlice′ restated for `Σ⁰`;
it is not needed.

## Refutation pass

* `n = 2` (`Fin 0`): `{yinf = 0}` is the whole carrier, `Σ⁰ = comp(q)`, (LC-Gen) is trivial with
  `σ = q'` and (M′-Gen) = (M-Gen).
* Flat `ℝⁿ`, `yinf = u'` the last `n - 2` coordinates, `c` a chart on an open `U`: see the flat
  check above; both children hold.
* Window-chart cost of (M′-Gen): `x_S ∈ S` needs ONE chart over the open window `(-3/4, -1/2)`,
  while `hsurv` gives a chart over `[t, -1/2]` for each `t` separately; the constant flow
  (line 7144: the flow-out `Σ⁰(t) × ℝ^{n-2}` is flat and complete, all its points survive)
  supplies a chart of fixed spatial size. This is the main cost of (M′-Gen), not a falsity.

No `hLim`, `CanonicalSplittingRegularity`, curvature decay, `hstar`, B1, `NashRowOriginalRadius*`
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

/-! ## The level-set component `Σ⁰` -/

section Component

variable {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ}

/-- **The level-set component `Σ⁰`** (Bamler III line 7140): the connected component through `q`
of the level set `{yinf = 0}` of the chart carrier. -/
def windowLevelComponentGen (c : F.RegularChart) (q : c.Carrier) (yinf : Fin k → c.Carrier → ℝ) :
    Set c.Carrier :=
  connectedComponentIn {q' | ∀ a, yinf a q' = 0} q

/-- `Σ⁰` lies in the carrier component of `q` and in the level set. -/
theorem windowLevelComponentGen_subset (c : F.RegularChart) (q : c.Carrier)
    (yinf : Fin k → c.Carrier → ℝ) :
    windowLevelComponentGen c q yinf ⊆
      connectedComponent q ∩ {q' | ∀ a, yinf a q' = 0} := by
  intro x hx
  refine ⟨?_, connectedComponentIn_subset _ _ hx⟩
  by_cases hq : q ∈ {q' : c.Carrier | ∀ a, yinf a q' = 0}
  · exact isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hq) hx
  · unfold windowLevelComponentGen at hx
    rw [connectedComponentIn_eq_empty hq] at hx
    exact hx.elim

end Component

/-! ## The two children of (M-Gen) -/

/-- **Child (M′-Gen): the worldline of a point of `Σ⁰` meets `S`** (Bamler III lines
7140–7141). Under the binders of (M-Gen): every point `q'` of the level-set component `Σ⁰` of `q`
is linked by one regular chart over `[-5/8, -1/2]` (`WindowFiberLinkGen`) to a point of the window
component `S = windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ …)`.

*TeX.* "the component `Σ⁰_∞` of `Σ_∞` that contains `x_∞` is complete and every point of `Σ⁰_∞`
survives within `ℛ` until any time of the time-interval `(-3/2, -1/2)`" (line 7141), with the
constant flow `ℛ'⁰ × ℝ^{n-2}` (lines 7142–7144).
*Why true.* `hsurv` at `t = -5/8` gives each `q' ∈ Σ⁰` a chart over `[-5/8, -1/2]`; the backward
worldline map `β : Σ⁰ → ℛ_{-5/8}` is continuous (charts of `hsurv` and
`regularChart_worldline_eq_of_eq`, time independence of transitions from `hlim`), `Σ⁰` is
connected, `β(q) = c₀(q₀, -5/8)` (`hx`, the chart `c₀` over `(-3/2, 0)`), so `β(Σ⁰)` is a
connected set of window points through the centre, inside `S`. The window chart of `β(q')` (one
chart over `(-3/4, -1/2)`) comes from the flat complete flow-out (`hRm`, `hfib`; module
docstring). Implied by (M-Gen) (`centredWindowLevelComponentMeetGen_of_meet`). `n = 2`: `Σ⁰ =
comp(q)`. *Size.* 250–350. -/
def CentredWindowLevelComponentMeetStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ windowLevelComponentGen c q yinf →
      ∃ xS : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        WindowFiberLinkGen c hq q' (xS : SliceManifold R.flow (-5 / 8) n)

/-- **Child (LC-Gen): level points of the carrier component lie on `Σ⁰`** (Bamler III lines
7142–7143, `Σ⁰_∞(t) ↔ ℛ'⁰_t × {0}`, `ℛ'⁰_t` a component). Under the binders of (M-Gen): every
`q' ∈ comp(q)` with `yinf(q') = 0` has `c(q', -1/2) = c(σ, -1/2)` for some `σ ∈ Σ⁰`.

*Why true, without (A-Gen) / (AC-L-Gen) / (ii-b-Gen) / (κ4-Gen).* Take a path `γ` in `comp(q)`
from `q` to `q'` and `t₁ ∈ (-3/4, -1/2)` with `[t₁, -1/2] ⊆ c.times` (`hint`). Put
`z_s = c(γ(s), t₁)` and `w_s = Ψ_{-u'(z_s)} z_s`: a path in the level slice
`{u' = 0} ∩ ℛ_{t₁}` (fields `continuousOn`, `regular`, `shift`, `zero` of `hS`; `u'` continuous),
`w₀ = z₀ = x_∞(t₁)` and `w₁ = z₁` (`u'(z_s) = yinf(γ s)`, time link SR-3). Let
`T = {s | w_s lies on the worldline over [t₁, -1/2] of some σ ∈ Σ⁰}`; `0 ∈ T`.
`T` is open: near `w_s = c''(b, t₁)` the points `w_{s'}` are `c''(b', t₁)`, and
`s' ↦ c⁻¹(c''(b', -1/2))` is a path in `{yinf = 0}` (time link) from `σ`, so stays in `Σ⁰`.
`T` is closed: a limit `w_s` of `w_{s_k}` (`s_k ∈ T`) is in the flow-out of `comp(q)` by
(AC-L-i-Gen) `CentredWindowLevelFlowOutClosedStatementGen` (the (i)-branch, over SB-A), from some
level `q''`; along the chart of `q''` the bases `σ_k → q''`, and `Σ⁰` is closed in `{yinf = 0}`.
So `1 ∈ T`, and worldline uniqueness on `[t₁, -1/2]` gives `c(σ, -1/2) = c(q', -1/2)`.
`n = 2`: `σ = q'`. *Size.* 200–300 (path, projection, two worldline-uniqueness steps). -/
def CentredWindowLevelCarrierComponentStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ q' : c.Carrier, q' ∈ connectedComponent q → (∀ a, yinf a q' = 0) →
      ∃ σ ∈ windowLevelComponentGen c q yinf,
        c.toSpaceTime (σ, ⟨-1 / 2, hq⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)

/-! ## The glues, proved -/

/-- **(M-Gen) over (M′-Gen) and (LC-Gen).** A level point `q'` of `comp(q)` has the point at
`-1/2` of some `σ ∈ Σ⁰` (LC-Gen); the link of `σ` to `S` (M′-Gen) is a link of `q'`, since
`WindowFiberLinkGen` only reads `c(·, -1/2)`. -/
theorem centredWindowLevelFlowOutMeetGen_of_children {n : ℕ}
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n)
    (hLC : CentredWindowLevelCarrierComponentStatementGen.{u} E n) :
    CentredWindowLevelFlowOutMeetStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq'c hq'0
  obtain ⟨σ, hσ, he⟩ := hLC hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' hq'c hq'0
  obtain ⟨xS, c', b, h₁, h₂, hU, e₁, e₂⟩ := hM' hP161 hdim h2n A X y s p B δ D h Y hent φ R C
    hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie
    hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS σ hσ
  exact ⟨xS, c', b, h₁, h₂, hU, e₁.trans he, e₂⟩

/-- **(M-Gen) ⇒ (M′-Gen)**: `Σ⁰ ⊆ comp(q) ∩ {yinf = 0}` (`windowLevelComponentGen_subset`), so
(M′-Gen) is no stronger than the frozen node. -/
theorem centredWindowLevelComponentMeetGen_of_meet {n : ℕ}
    (hM : CentredWindowLevelFlowOutMeetStatementGen.{u} E n) :
    CentredWindowLevelComponentMeetStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' hq'
  obtain ⟨hq'c, hq'0⟩ := windowLevelComponentGen_subset c q yinf hq'
  exact hM hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe ξ
    hξ u' Ψ htie' hS q' hq'c hq'0

/-- **(κ4-Gen) levelSurvival over its open leaves, (M-Gen) split**: (i-a-1-Gen) SliceBounded
(SB-A), (SR-1-Gen), (SR-2-Gen), (SR-3-Gen) time link, (M′-Gen) and (LC-Gen); through
`centredLimitWindowLevelSurvivalGen_of_openLeaves` (J364). -/
theorem centredLimitWindowLevelSurvivalGen_of_meetLeaves {n : ℕ}
    (hA : CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n)
    (h1 : CentredWindowLevelSliceConnectedStatementGen.{u} E n)
    (h2 : CentredWindowLevelSliceReachClopenStatementGen.{u} E n)
    (hTL : CentredWindowTimeLinkStatementGen.{u} E n)
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n)
    (hLC : CentredWindowLevelCarrierComponentStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_openLeaves hA h1 h2 hTL
    (centredWindowLevelFlowOutMeetGen_of_children hM' hLC)

end RicciFlow.Bamler.Structure
