/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorClosedGenSplit
import RicciFlow.Bamler.Structure.WindowFiberLinkMapProof

/-! # (i-a-1-Gen) SliceBounded over a local re-basing child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (i-a-1-Gen) `CentredWindowLevelFlowOutSliceBoundedStatementGen E n`
(`CentredWindowLevelSurvivorClosedGenSplit.lean`), job J361.

`centredWindowLevelFlowOutSliceBoundedGen_of_children` proves it over one child,

* (SB-A) `CentredWindowLevelFlowOutLocalRebaseStatementGen` (local re-basing near `w'`): some
  neighbourhood `U` of `w'` has the property that every time-`τ` flow-out point `x ∈ U` is the
  time-`τ` point of a chart worldline from a level point `q'` of the component of `q` with
  `d_{g(-1/2)}(q₀, q') < 1`, for every base point `q₀` of every time-`τ` flow-out point of `U`.

and the proved finite-distance lemma `edist_ne_top_of_mem_connectedComponent`
(`WindowFiberLinkMapProof.lean`), which bounds `d(q, q₀) < ∞`.

(SB-3) Glue. Take `U` from (SB-A); the closure hypothesis gives one time-`τ` flow-out point
`x₀ ∈ U` with base `q₀ ∈ [q]`, obtained once. Put `r = d(q, q₀) + 1`. For a neighbourhood `V`
of `w'`, the closure hypothesis gives a time-`τ` flow-out point `x ∈ V ∩ U`; (SB-A) re-bases it
at `q'` with `d(q₀, q') < 1`, so `q' ∈ B(q, r)` by the triangle inequality; `x` is regular since
the flow-out lies in `ℛ`.

## Refutation pass for (SB-A)

(SB-A) is true: it is (SB-1) + (SB-2) of the brief. (SB-1) `F_τ : Σ⁰ → {u' = 0} ∩ ℛ_τ` is a
local isometry (`hRm`: `Rm = 0` before `-1/2`, so the worldline flow is an isometry of slices;
the time link `u'(c'(b, τ)) = yinf(q') = 0` puts the image in `{u' = 0}`, of the same dimension
`2` as `Σ⁰`). (SB-2) Choose `U` with time-`τ` part inside a small flat ball of `ℛ_τ` around `w'`
on which `{u' = 0}` is convex (`IsPastSpacetimeSplittingGen`: `Hess u' = 0`), of diameter `< 1`.
For flow-out points `x₀, x ∈ U` and a base `q₀` of `x₀`, lift the level segment `[x₀, x]`
through `F_τ` from `q₀`. The maximal lift has length `< 1`, so it stays in
`{yinf = 0} ∩ closure (B(q, d(q, q₀) + 1))`, compact by `hfib`; a limit point `q*` survives to
time `τ` by `hsurv` (every level point does), and (SB-1) at `q*` extends the lift. So the lift
reaches `x` at a level point `q'` joined to `q₀` by a path (`q' ∈ [q]`) of length `< 1`.
`hfib` enters only through compactness of the lifted path, not completeness of `Σ⁰` (the toy
`Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean` keeps (SB-A) true and only breaks the
closure step of the grandparent). Dimension-free. Does not use `hLim`, CSR, curvature decay,
`hstar`, or `NashRowOriginalRadius*`. *Size.* 250–350 (split as (SB-1) local section of `F_τ`
with small displacement near each level point; (SB-2) lift along level segments).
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

/-- **Child (SB-A of (i-a-1-Gen)): local re-basing near `w'`** (Bamler III lines 7137–7143;
(SB-1) `F_τ` a local isometry, (SB-2) lifting short level segments). Under the binders of
(i-a-1-Gen): some neighbourhood `U` of `w'` is such that, for every time-`τ` flow-out point
`x₀ ∈ U` with chart witnesses `c₁, b₁` and base point `q₀` (given as data), every time-`τ`
flow-out point `x ∈ U` is the time-`τ` point of a chart worldline over `[τ, -1/2]` from a level
point `q'` of the component of `q` with `q'` in the open ball `B_{g(-1/2)}(q₀, 1)`.

*Why true.* See the module docstring: the level segment from `x₀` to `x` (length `< 1`) lifts
through the local isometry `F_τ` from `q₀`, using `hfib` and `hsurv` to continue the lift.
*Size.* 250–350. -/
def CentredWindowLevelFlowOutLocalRebaseStatementGen (E : Type uE) [NormedAddCommGroup E]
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
        ∀ x ∈ windowLevelFlowOutGen c hq q yinf, (x : R.flow.SpaceTime) ∈ U →
          (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
          ∃ (c' : R.flow.RegularChart) (b : c'.Carrier)
            (hτ : ((w' : R.flow.SpaceTime).time : ℝ) ∈ c'.times)
            (h₁ : (-1 / 2 : ℝ) ∈ c'.times) (q' : c.Carrier),
            uIcc ((w' : R.flow.SpaceTime).time : ℝ) (-1 / 2) ⊆ c'.times ∧
            c'.toSpaceTime (b, ⟨_, hτ⟩) = x ∧
            c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
            q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
            q' ∈ riemannianBallOf (c.metric (-1 / 2)) q₀ 1

/-- **(i-a-1-Gen) over (SB-A)** (Bamler III lines 7137–7143). The bounded-lifts statement
follows from local re-basing near `w'` and finiteness of distances in a connected component. -/
theorem centredWindowLevelFlowOutSliceBoundedGen_of_children {n : ℕ}
    (hA : CentredWindowLevelFlowOutLocalRebaseStatementGen.{u} E n) :
    CentredWindowLevelFlowOutSliceBoundedStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨U, hU, hreb⟩ := hA hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨_, hzU, x₀, ⟨hx₀fo, hx₀t⟩, rfl⟩ := mem_closure_iff_nhds.1 hw'cl U hU
  obtain ⟨-, c₁, b₁, τ₁, h₁₁, p₀, hI₁, hb₁, hbase₁, hcc₁, hlev₁⟩ := hx₀fo
  have hfin : riemannianEDistOf (c.metric (-1 / 2)) q p₀ ≠ ⊤ :=
    WindowFiberLinkMapProof.edist_ne_top_of_mem_connectedComponent c (-1 / 2) hcc₁
  refine ⟨(riemannianEDistOf (c.metric (-1 / 2)) q p₀).toReal + 1, fun V hV => ?_⟩
  obtain ⟨_, hzVU, x, ⟨hxfo, hxt⟩, rfl⟩ :=
    mem_closure_iff_nhds.1 hw'cl (V ∩ U) (inter_mem hV hU)
  obtain ⟨c', b, hτ, h₁, q', hI, hb, hbase, hcc, hlev, hball⟩ :=
    hreb x₀ c₁ b₁ τ₁ h₁₁ p₀ hzU hx₀t hI₁ hb₁ hbase₁ hcc₁ hlev₁ x hxfo hzVU.2 hxt
  refine ⟨c', b, hτ, h₁, q', hI, ?_, ?_, hbase, hcc, hlev, subset_closure ?_⟩
  · rw [hb]
    exact x.2
  · rw [hb]
    exact hzVU.1
  · change riemannianEDistOf (c.metric (-1 / 2)) q q' <
      ENNReal.ofReal ((riemannianEDistOf (c.metric (-1 / 2)) q p₀).toReal + 1)
    have hball' : riemannianEDistOf (c.metric (-1 / 2)) p₀ q' < ENNReal.ofReal 1 := hball
    calc riemannianEDistOf (c.metric (-1 / 2)) q q'
        ≤ riemannianEDistOf (c.metric (-1 / 2)) q p₀ +
            riemannianEDistOf (c.metric (-1 / 2)) p₀ q' := riemannianEDistOf_triangle _ _ _ _
      _ < riemannianEDistOf (c.metric (-1 / 2)) q p₀ + ENNReal.ofReal 1 :=
          ENNReal.add_lt_add_left hfin hball'
      _ = ENNReal.ofReal ((riemannianEDistOf (c.metric (-1 / 2)) q p₀).toReal + 1) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hfin]

/-- **(κ4-Gen) over (SB-A), (ii-a-Gen) SurvivorReach and (ii-b-Gen) FlowOutSurvivor**, through
`centredLimitWindowLevelSurvivalGen_of_leaves` (J351). -/
theorem centredLimitWindowLevelSurvivalGen_of_rebase {n : ℕ}
    (hA : CentredWindowLevelFlowOutLocalRebaseStatementGen.{u} E n)
    (hR : CentredWindowLevelSurvivorReachStatementGen.{u} E n)
    (hU : CentredWindowLevelFlowOutSurvivorStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  centredLimitWindowLevelSurvivalGen_of_leaves
    (centredWindowLevelFlowOutSliceBoundedGen_of_children hA) hR hU

end RicciFlow.Bamler.Structure
