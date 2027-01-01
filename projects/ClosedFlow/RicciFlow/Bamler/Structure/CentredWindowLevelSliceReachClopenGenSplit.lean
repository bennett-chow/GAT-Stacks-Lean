/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutLocalRebaseGenSplit

/-! # (SR-2-Gen) Clopen reach over two children: openness and closedness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7142 (the backward worldline map of `Σ⁰` onto a component of the level set). Target: the
frozen (SR-2-Gen) `CentredWindowLevelSliceReachClopenStatementGen`
(`CentredWindowLevelSurvivorReachGenSplit.lean`), job J375.
`centredWindowLevelSliceReachClopenGen_of_children` proves it over

* (SR-2o-Gen) `CentredWindowLevelSliceReachOpenStatementGen`: the reached part of the level slice
  `L = S ∩ {u' = 0}` at time `-5/8` is open in `L`;
* (SR-2c-Gen) `CentredWindowLevelSliceReachClosedStatementGen`: it is closed in `L`;
* (SR-3-Gen) `CentredWindowTimeLinkStatementGen` (J362), used only to supply, at the given data,
  the time link `u'(c''(b, t)) = yinf(q')` that both children take as a hypothesis.

Both children carry the binders of (SR-2-Gen) unchanged, plus the instantiated time link (a
consequence of the sibling (SR-3-Gen), not of the conclusion).

**Preferred route.** `centredWindowLevelSliceReachClopenGen_of_segmentLift` proves (SR-2-Gen)
over J372's (SB-2) `CentredWindowLevelSegmentLiftStatementGen`
(`CentredWindowLevelFlowOutLocalRebaseGenSplit.lean`) alone, with the same binders: at a level
point `w'` (time `-5/8`) in the closure of the reached points, (SB-2) gives a neighbourhood `U`
in which one reached point re-bases every level point; the level slice carries the subspace
topology of the regular part, so `U` pulls back to a neighbourhood in `L`. This gives openness
(at reached points) and closedness (at limit points) together; (SR-2o-Gen), (SR-2c-Gen) are then
not needed.

## Refutation pass

* `n = 2` (`Fin 0`): the time link is vacuous, `L = S`, and the children say the worldline image
  of `comp(q)` at time `-5/8` is open, resp. closed, in `S`.
* Flat `ℝⁿ`, `yinf`, `u'` the last `n - 2` coordinates: every point of `L` is reached by a
  straight worldline, so the reached set is all of `L`, open and closed.
* Neither child follows from the other: in a flow whose `-1/2` slice has a removed point, the
  backward image is open but may miss a limit point (closedness needs `hfib`, `hsurv`); a single
  reached point is closed but not open (openness needs the charts).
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

/-! ## The children (binders of (SR-2-Gen), plus the instantiated time link) -/

/-- **Child (SR-2o-Gen): the reached level points are open in the level part** (Bamler III lines
7140–7142).

*TeX.* The image of `F_{-5/8} : Σ⁰ → L` is open in `L`.

*Why true.* Let `z ∈ L` be reached by `c''`, `b`, `q'`. The chart `c''` is a homeomorphism of
`c''.Carrier × times` onto an open subset of the regular part, so the time-`-5/8` points
`c''(b', -5/8)`, `b'` near `b`, cover a neighbourhood of `z` in the slice `S`. Each such `b'` has
`c''(b', -1/2)` regular and near `c(q', -1/2)`, hence equal to `c(q'', -1/2)` for some `q''` in a
connected chart neighbourhood of `q'` (so `q'' ∈ comp(q)`), and for `c''(b', -5/8) ∈ L` the time
link gives `yinf(q'') = u'(c''(b', -5/8)) = 0`. So that neighbourhood of `z` in `L` is reached.
*Size.* 100–150 (chart-image openness at two times). -/
def CentredWindowLevelSliceReachOpenStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      (∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
        (ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
        Icc t (-1 / 2) ⊆ c''.times →
        c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
        ∀ a, u' a (c''.toSpaceTime (b, ⟨t, ht⟩)) = yinf a q') →
    IsOpen {z : windowLevelSliceGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) u' |
      z.1 ∈ windowSliceReachGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) c hq q yinf}

/-- **Child (SR-2c-Gen): the reached level points are closed in the level part** (Bamler III lines
7140–7142).

*TeX.* The image of `F_{-5/8} : Σ⁰ → L` is closed in `L`.

*Why true.* `Rm = 0` before `-1/2` (`hRm`) makes the regular part a static flow there, so
`F_{-5/8}` is a local isometry from `Σ⁰` (metric `c.metric (-1/2)`) into `L`. Let `z_k → z_∞` in
`L`, `z_k` reached from `q'_k ∈ Σ⁰`. A short path in `L` from `z_k` to `z_m` lifts (local isometry,
time link for `yinf = 0` along the lift) to a path in `Σ⁰` of the same length, so the `q'_k` lie
in a bounded level ball around `q'_{k₀}`; `hfib` makes that set compact, so a subsequence
converges to `q'_∞ ∈ {yinf = 0} ∩ comp(q)` (both closed). `hsurv` gives a chart over
`[-5/8, -1/2]` through `c(q'_∞, -1/2)`; its time-`-5/8` point is the limit of the `z_k` (worldline
uniqueness, `regularChart_worldline_eq_of_eq`), i.e. `z_∞`, which is therefore reached.
*Size.* 180–250 (path lifting as in (i-a-1-Gen)); split further into lifting and limit. -/
def CentredWindowLevelSliceReachClosedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      (∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
        (ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
        Icc t (-1 / 2) ⊆ c''.times →
        c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
        ∀ a, u' a (c''.toSpaceTime (b, ⟨t, ht⟩)) = yinf a q') →
    IsClosed {z : windowLevelSliceGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) u' |
      z.1 ∈ windowSliceReachGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) c hq q yinf}

/-! ## The glue -/

/-- **(SR-2-Gen) over (SR-2o-Gen), (SR-2c-Gen) and (SR-3-Gen).** The time link (SR-3-Gen) at the
given data supplies the children's extra hypothesis; open and closed is clopen. -/
theorem centredWindowLevelSliceReachClopenGen_of_children {n : ℕ}
    (ho : CentredWindowLevelSliceReachOpenStatementGen.{u} E n)
    (hc : CentredWindowLevelSliceReachClosedStatementGen.{u} E n)
    (h3 : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSliceReachClopenStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS
  have hT := h3 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  exact ⟨hc hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
      yS hcl hgr hhe ξ hξ u' Ψ htie' hS hT,
    ho hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
      yS hcl hgr hhe ξ hξ u' Ψ htie' hS hT⟩


/-! ## (SR-2-Gen) over J372's level-segment lift (SB-2) -/

/-- **(SR-2-Gen) over (SB-2) `CentredWindowLevelSegmentLiftStatementGen` (J372).** Let `ι` send
a level point to its point of space-time (continuous: subspace topologies). A reached point is a
time-`-5/8` flow-out point. At a level point `z'` in the closure of the reached points, (SB-2)
gives `U ∈ 𝓝 (ι z')` such that one reached point in `U` re-bases every level point in `U`; so
`ι⁻¹ U` is a neighbourhood of `z'` in `L`, contained in the reached set as soon as it meets it.
Applied at reached points this is openness, at limit points closedness. -/
theorem centredWindowLevelSliceReachClopenGen_of_segmentLift {n : ℕ}
    (hSB2 : CentredWindowLevelSegmentLiftStatementGen.{u} E n) :
    CentredWindowLevelSliceReachClopenStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS
  have hL := hSB2 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  set x₀ := windowCentrePointGen c₀ q₀ hc₀d hc₀t with hx₀
  set Rch : Set (windowLevelSliceGen x₀ u') :=
    {z | z.1 ∈ windowSliceReachGen x₀ c hq q yinf} with hRch
  let ι : windowLevelSliceGen x₀ u' → R.flow.regularPart :=
    fun z => ((z.1 : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart)
  have hι : Continuous fun z => (ι z : R.flow.SpaceTime) :=
    continuous_subtype_val.comp (SliceManifold.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hιt : ∀ z, ((ι z : R.flow.SpaceTime).time : ℝ) = -5 / 8 :=
    fun z => SliceManifold.time_val _
  have hιw : ∀ z, ((ι z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := by
    intro z
    rw [hιt z]
    constructor <;> norm_num
  have hιtt : ∀ z z', (ι z : R.flow.SpaceTime).time = (ι z' : R.flow.SpaceTime).time :=
    fun z z' => Subtype.ext ((hιt z).trans (hιt z').symm)
  have hI58 : uIcc (-5 / 8 : ℝ) (-1 / 2) = Icc (-5 / 8 : ℝ) (-1 / 2) := uIcc_of_le (by norm_num)
  -- reached points are time-`-5/8` flow-out points
  have hflow : ∀ z' : windowLevelSliceGen x₀ u', MapsTo ι Rch
      (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (ι z' : R.flow.SpaceTime).time}) := by
    rintro z' z ⟨q', hq'c, hq'0, c'', b, h₅, h₁, hIc, hz5, hz1⟩
    refine ⟨⟨hιw z, c'', b, ⟨-5 / 8, h₅⟩, h₁, q', ?_, hz5, hz1, hq'c, hq'0⟩, hιtt z z'⟩
    change uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.times
    rw [hI58]
    exact hIc
  -- inside the neighbourhood of (SB-2), one reached point re-bases every level point
  have key : ∀ z' : windowLevelSliceGen x₀ u',
      (ι z' : R.flow.SpaceTime) ∈ closure (Subtype.val '' (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (ι z' : R.flow.SpaceTime).time})) →
      ∃ U ∈ 𝓝 (ι z' : R.flow.SpaceTime), ∀ z ∈ Rch, (ι z : R.flow.SpaceTime) ∈ U →
        ∀ z'' : windowLevelSliceGen x₀ u', (ι z'' : R.flow.SpaceTime) ∈ U → z'' ∈ Rch := by
    intro z' hcl'
    obtain ⟨U, hU, hUl⟩ := hL (ι z') (hιw z') hcl'
    refine ⟨U, hU, ?_⟩
    rintro z ⟨q', hq'c, hq'0, c'', b, h₅, h₁, hIc, hz5, hz1⟩ hzU z'' hz''U
    obtain ⟨c', b', hτ, h₁', q'', hI', hc5, hc1, hq''c, hq''0, -⟩ :=
      hUl (ι z) c'' b ⟨-5 / 8, h₅⟩ h₁ q' hzU (hιtt z z') (by rw [hI58]; exact hIc) hz5 hz1
        hq'c hq'0 (ι z'') hz''U (hιtt z'' z') (fun a => z''.2 a)
    have e : ((ι z' : R.flow.SpaceTime).time : ℝ) = -5 / 8 := hιt z'
    have h₅' : (-5 / 8 : ℝ) ∈ c'.times := e ▸ hτ
    rw [e, hI58] at hI'
    have ht : (⟨-5 / 8, h₅'⟩ : c'.times) = ⟨_, hτ⟩ := Subtype.ext e.symm
    exact ⟨q'', hq''c, hq''0, c', b', h₅', h₁', hI', by rw [ht]; exact hc5, hc1⟩
  constructor
  · refine isClosed_of_closure_subset fun z' hz' => ?_
    have hcl' : (ι z' : R.flow.SpaceTime) ∈ closure (Subtype.val ''
        (windowLevelFlowOutGen c hq q yinf ∩
          {x | (x : R.flow.SpaceTime).time = (ι z' : R.flow.SpaceTime).time})) :=
      map_mem_closure (f := fun z : windowLevelSliceGen x₀ u' => (ι z : R.flow.SpaceTime)) hι hz'
        fun z hz => ⟨ι z, hflow z' hz, rfl⟩
    obtain ⟨U, hU, hUl⟩ := key z' hcl'
    obtain ⟨z, hzU, hzR⟩ :=
      mem_closure_iff_nhds.1 hz' _ (hι.continuousAt.preimage_mem_nhds hU)
    exact hUl z hzR hzU z' (mem_of_mem_nhds hU)
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨U, hU, hUl⟩ := key z (subset_closure ⟨ι z, hflow z hz, rfl⟩)
    exact Filter.mem_of_superset (hι.continuousAt.preimage_mem_nhds hU)
      fun z'' hz'' => hUl z hz (mem_of_mem_nhds hU) z'' hz''

end RicciFlow.Bamler.Structure
