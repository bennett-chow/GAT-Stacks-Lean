/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorClosedGenSplit

/-! # (ii-a-Gen) SurvivorReach over three children: connected level slice, clopen reach, time link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7140–7144 ("the flow `ℛ'⁰ × ℝ^{n-2}` is constant ... every point of the level set survives back
to the base slice along a regular worldline"). Target: the frozen (ii-a-Gen)
`CentredWindowLevelSurvivorReachStatementGen` (`CentredWindowLevelSurvivorClosedGenSplit.lean`),
job J362. `centredWindowLevelSurvivorReachGen_of_children` proves it over

* (SR-1-Gen) `CentredWindowLevelSliceConnectedStatementGen`: the level part
  `L = S ∩ {u' = 0}` of the window component `S` at time `-5/8` is preconnected;
* (SR-2-Gen) `CentredWindowLevelSliceReachClopenStatementGen`: the points of `L` reached at
  time `-5/8` by a regular worldline from `Σ⁰ = {yinf = 0} ∩ comp(q)` (`windowSliceReachGen`)
  form a clopen subset of `L`;
* (SR-3-Gen) `CentredWindowTimeLinkStatementGen`: the time link `u'(c''(b, t)) = yinf(q')`
  along a regular chart over `[t, -1/2]` through `c(q', -1/2)`, `t` a window time.

The glue (proved here, no analysis): a window survivor `x = c'(b', τ)` with `u'(x) = 0` has
`x₁ = c'(b', -5/8) ∈ L` (`timeConst`); the centre `c₀(q₀, -5/8)` lies in `L` (SR-3) and is reached
from `q` by `c₀`; so `L` is reached (SR-1, SR-2); the worldline of the reaching `q' ∈ Σ⁰` is
carried to `x` by the chart of `hsurv` (two applications of `regularChart_worldline_eq_of_eq`,
time independence of transitions from `hlim`).

## Refutation pass

* The ties are not vacuous in the window: the Gen past rows start at
  `pastLimitRow_shiftStart = -(1/2 + δᵢ⁻¹)` (J351 note), so the shift toy
  `Checks/ClaudeC/PastTieVacuousToyRefute001.lean` (`u' + v₀`) does not apply; SR-3 fails for a
  vacuous tie exactly as the parent does, no worse.
* `n = 2` (`Fin 0`): `u'`, `yinf` are vacuous, `L = S` (SR-1 is the connectedness of the
  component `S`), SR-3 is empty, SR-2 says the worldline image of `comp(q)` is clopen in `S`.
* Flat `ℝⁿ`, `yinf`, `u'` the last `n - 2` coordinates: `L = {u' = 0} ∩ S` is a connected
  `2`-plane piece, every point reached from `Σ⁰` by a straight worldline.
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

section Vocabulary

variable {I : Set ℝ} {F : MetricFlow.{u} I} {n k : ℕ}

/-- **The level part `L = S ∩ {u' = 0}` of the window component** `S = windowSliceComponentGen F
x₀` at time `-5/8` (Bamler III line 7141, `ℛ'⁰` read at time `-5/8`). -/
def windowLevelSliceGen (x₀ : SliceManifold F (-5 / 8) n) (u' : Fin k → F.SpaceTime → ℝ) :
    Set (windowSliceComponentGen F x₀) :=
  {z | ∀ a, u' a (((z : SliceManifold F (-5 / 8) n) : F.regularPart) : F.SpaceTime) = 0}

/-- **The points of `S` reached from `Σ⁰`**: `z ∈ S` with a regular chart `c''` over
`[-5/8, -1/2]` whose worldline runs from `z` at `-5/8` to `c(q', -1/2)` for a point `q'` of the
connected component of `q` with `yinf(q') = 0` (Bamler III lines 7141–7142). -/
def windowSliceReachGen (x₀ : SliceManifold F (-5 / 8) n) (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (q : c.Carrier) (yinf : Fin k → c.Carrier → ℝ) :
    Set (windowSliceComponentGen F x₀) :=
  {z | ∃ q' : c.Carrier, q' ∈ connectedComponent q ∧ (∀ a, yinf a q' = 0) ∧
    ∃ (c'' : F.RegularChart) (b : c''.Carrier) (h₅ : (-5 / 8 : ℝ) ∈ c''.times)
      (h₁ : (-1 / 2 : ℝ) ∈ c''.times), Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c''.times ∧
      c''.toSpaceTime (b, ⟨-5 / 8, h₅⟩) =
        (((z : SliceManifold F (-5 / 8) n) : F.regularPart) : F.SpaceTime) ∧
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)}

end Vocabulary

/-! ## The children (binders of (ii-a-Gen) before its conclusion) -/

/-- **Child (SR-1-Gen): the level part of the window component is preconnected** (Bamler III
line 7131, `ℛ_{<-1/2} ≅ ℛ' × ℝ^{n-2}`, and line 7141).

*TeX.* `L := S ∩ {y_∞ = 0}` is connected, `S` the window component at time `-5/8`.

*Why true.* The slice action preserves `S` ((AC-T-Gen) `centredWindowSurvivorTranslateGen`,
read at time `-5/8`) and shifts `u'` (`shift`), so `r(z) = Ψ_{-u'(z)}(z)` is a continuous
(`continuousOn`, `continuousOn_coord`) retraction of `S` onto `L`; `L = r(S)` is the image of
the connected `S`. `n = 2`: `L = S`. *Size.* 120–200 (continuity of `r` in the slice-manifold
topology is the work). -/
def CentredWindowLevelSliceConnectedStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    IsPreconnected (windowLevelSliceGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) u')

/-- **Child (SR-2-Gen): the reached level points are clopen in the level part** (Bamler III
lines 7140–7142: the backward worldline map of `Σ⁰` is a covering onto a component).

*TeX.* `F_{-5/8} : Σ⁰ → L`, `q' ↦` the time-`-5/8` point of the worldline of `c(q', -1/2)`,
has open and closed image in `L`.

*Why true.* Open: a chart `c''` through a reached point reaches the nearby points of `L` from
nearby points of the `-1/2` slice (open charts), which lie in `comp(q)` and, by the time link,
in `{yinf = 0}`. Closed: `F_{-5/8}` is a local isometry (`Rm = 0` before `-1/2`, `hRm`), so a
short path in `L` from a reached point lifts to `Σ⁰` with bounded base points; `hfib` (compact
level balls) gives a limit `q'∞ ∈ Σ⁰` (components are closed), whose worldline (`hsurv`) reaches
the limit point. Dimension-free. *Size.* 250–350 (path lifting as in (i-a-1-Gen)). -/
def CentredWindowLevelSliceReachClopenStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    IsClopen {z : windowLevelSliceGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) u' |
      z.1 ∈ windowSliceReachGen (windowCentrePointGen c₀ q₀ hc₀d hc₀t) c hq q yinf}

/-- **Child (SR-3-Gen): the time link** (Bamler III line 7131, identities `eq_y_infty_identities`
with `∂_t y_∞ = 0`, and line 7141). Along a regular chart `c''` over `[t, -1/2]`, `t` a window
time, whose worldline ends at `c(q', -1/2)`: `u'(c''(b, t)) = yinf(q')`.

*TeX.* `y_∞(x(t)) = y_∞(x(-1/2))` along regular worldlines, `y_∞|_{-1/2} = yinf`.

*Why true.* `c''(b, t)` is regular at a time `< -1/2`, so `u'` there is the tie limit `htie'`
of the row coordinates at row time `sᵢ + 1/2 + t`; `yinf(q')` is the tie `htie` at row time
`sᵢ` (`centredSplitCoordGen` at `sᵢ` is `centredPoleCoordsGen` at `sᵢ + 1/2 - 1/2`). Row points
along the worldline (Bamler II Claim 9.12.1 / Theorem 9.31) carry both, and
`∂_t yᵢ = Δyᵢ → 0` on the rows (heat equation, Hessian decay of the strong splitting) on the
window, so the two limits agree; the ties are not vacuous (`pastLimitRow_shiftStart`). The
`n = 4` docstring of `CentredWindowLevelFlowOutIdentProof.lean` uses the same link for (a), (b).
`n = 2`: empty. *Size.* 200–300. -/
def CentredWindowTimeLinkStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
      (ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∀ a, u' a (c''.toSpaceTime (b, ⟨t, ht⟩)) = yinf a q'

/-! ## The glue -/

/-- **(ii-a-Gen) over (SR-1-Gen), (SR-2-Gen), (SR-3-Gen).** The window chart `c'` of `x` gives
`x₁ = c'(b', -5/8) ∈ L` (`timeConst`); the centre point is in `L` (SR-3) and reached by `c₀`;
`L` is preconnected (SR-1) and its reached part clopen (SR-2), so `x₁` is reached from some
`q' ∈ Σ⁰`; the chart of `hsurv` for `q'` at an earlier time agrees with the reaching chart at
`-1/2`, hence at `-5/8`, hence with `c'` at `τ`, so it carries `x`. -/
theorem centredWindowLevelSurvivorReachGen_of_children {n : ℕ}
    (h1 : CentredWindowLevelSliceConnectedStatementGen.{u} E n)
    (h2 : CentredWindowLevelSliceReachClopenStatementGen.{u} E n)
    (h3 : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSurvivorReachStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS x hxt hxS hxu
  have hC := h1 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  have hO := h2 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  have hT := h3 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hlim.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  have hreg : ∀ q₁ : c.Carrier, R.flow.IsRegularPoint (c.toSpaceTime (q₁, ⟨-1 / 2, hq⟩)) :=
    fun q₁ => c.isRegularPoint (q₁, ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  set x₀ := windowCentrePointGen c₀ q₀ hc₀d hc₀t with hx₀
  -- the window chart of `x`; `x₁ = c'(b', -5/8)` is level
  obtain ⟨c', b', τ, h₂, x₁, hI, hcx, hx₁⟩ := hxS
  have hτx : (τ : ℝ) = ((x : R.flow.SpaceTime).time : ℝ) := by
    have := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hcx
    simpa only [RegularChart.toSpaceTime_time] using this
  have hτw : (τ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := hτx ▸ hxt
  have hO' : Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c'.openTimes := regularChart_Ioo_subset_openTimes c' hI
  have h58w : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  have hx₁L : x₁ ∈ windowLevelSliceGen x₀ u' := by
    refine fun a => ?_
    have := hS.timeConst c' b' τ ⟨-5 / 8, h₂⟩ (hO' hτw) (hO' h58w) hτw.2 h58w.2 a
    rw [← hx₁, ← this, hcx]
    exact hxu a
  -- the centre is level and reached
  have h58c₀ : (-5 / 8 : ℝ) ∈ c₀.times := hc₀t ⟨by norm_num, by norm_num⟩
  have hIc₀ : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c₀.times := fun t ht =>
    hc₀t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set z₀ : windowSliceComponentGen R.flow x₀ := ⟨x₀, windowCentrePointGen_mem c₀ q₀ hc₀d hc₀t⟩
    with hz₀def
  have hz₀ : (((z₀ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) =
      c₀.toSpaceTime (q₀, ⟨-5 / 8, h58c₀⟩) := rfl
  have hz₀L : z₀ ∈ windowLevelSliceGen x₀ u' := by
    refine fun a => ?_
    rw [hz₀, hT q c₀ q₀ (-5 / 8) h58c₀ hq₀ h58w hIc₀ hx.symm a]
    exact hzero a
  have hz₀R : z₀ ∈ windowSliceReachGen x₀ c hq q yinf :=
    ⟨q, mem_connectedComponent, hzero, c₀, q₀, h58c₀, hq₀, hIc₀, hz₀.symm, hx.symm⟩
  -- connectedness: every level point is reached
  have := isPreconnected_iff_preconnectedSpace.1 hC
  have huniv := hO.eq_univ ⟨⟨z₀, hz₀L⟩, hz₀R⟩
  have hx₁R : x₁ ∈ windowSliceReachGen x₀ c hq q yinf := by
    have hmem : (⟨x₁, hx₁L⟩ : windowLevelSliceGen x₀ u') ∈
        {z : windowLevelSliceGen x₀ u' | z.1 ∈ windowSliceReachGen x₀ c hq q yinf} := by
      rw [huniv]
      exact mem_univ _
    exact hmem
  obtain ⟨q', hq'c, hq'0, c'', b, h₅, h₁, hIc'', hc''5, hc''1⟩ := hx₁R
  -- transport to `x` by worldline uniqueness
  set lo : ℝ := min (τ : ℝ) (-5 / 8) with hlo
  set hi : ℝ := max (τ : ℝ) (-5 / 8) with hhi
  have hlo3 : -3 / 4 < lo := lt_min hτw.1 (by norm_num)
  have hhi2 : hi < -1 / 2 := max_lt hτw.2 (by norm_num)
  set t₀ : ℝ := (-3 / 4 + lo) / 2 with ht₀
  have ht₀l : -3 / 4 < t₀ := by rw [ht₀]; linarith
  have ht₀lo : t₀ < lo := by rw [ht₀]; linarith
  have hloτ : lo ≤ (τ : ℝ) := min_le_left _ _
  have hlo5 : lo ≤ -5 / 8 := min_le_right _ _
  obtain ⟨c₃, q₃, h₁₃, -, hsub₃, hend₃⟩ := hsurv q' hq'0 t₀ ⟨ht₀l, by linarith⟩
  rw [uIcc_of_le (by linarith)] at hsub₃
  have hO₃ : Ioo t₀ (-1 / 2) ⊆ c₃.openTimes :=
    regularChart_Ioo_subset_openTimes c₃ (Ioo_subset_Icc_self.trans hsub₃)
  have h12₃ : (-1 / 2 : ℝ) ∈ c₃.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c₃ (q₃, ⟨-1 / 2, h₁₃⟩) (hend₃ ▸ hreg q')
  have h12'' : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-1 / 2, h₁⟩) (hc''1 ▸ hreg q')
  have h58'' : (-5 / 8 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-5 / 8, h₅⟩)
      (hc''5 ▸ ((x₁ : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart).2)
  have hI₃ : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c₃.times :=
    (Icc_subset_Icc (by linarith) le_rfl).trans hsub₃
  have h58₃ : (-5 / 8 : ℝ) ∈ c₃.openTimes := hO₃ ⟨by linarith, by norm_num⟩
  have hA : c₃.toSpaceTime (q₃, ⟨-5 / 8, hI₃ ⟨le_rfl, by norm_num⟩⟩) =
      c''.toSpaceTime (b, ⟨-5 / 8, hIc'' ⟨le_rfl, by norm_num⟩⟩) :=
    regularChart_worldline_eq_of_eq hTI c₃ c'' hI₃ hIc'' h58₃ h12₃ h58'' h12''
      (s₀ := -1 / 2) (s₁ := -5 / 8) (p := q₃) (q := b) ⟨by norm_num, le_rfl⟩
      ⟨le_rfl, by norm_num⟩ (hend₃.trans hc''1.symm)
  have hJ : Icc lo hi ⊆ Ioo (-3 / 4 : ℝ) (-1 / 2) := fun t ht =>
    ⟨lt_of_lt_of_le hlo3 ht.1, lt_of_le_of_lt ht.2 hhi2⟩
  have hJ₃ : Icc lo hi ⊆ Ioo t₀ (-1 / 2) := fun t ht =>
    ⟨lt_of_lt_of_le ht₀lo ht.1, lt_of_le_of_lt ht.2 hhi2⟩
  have hJc' : Icc lo hi ⊆ c'.times := hJ.trans hI
  have hJc₃ : Icc lo hi ⊆ c₃.times := hJ₃.trans (Ioo_subset_Icc_self.trans hsub₃)
  have hτJ : (τ : ℝ) ∈ Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
  have h5J : (-5 / 8 : ℝ) ∈ Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
  have hloJ : lo ∈ Icc lo hi := ⟨le_rfl, min_le_max⟩
  have hhiJ : hi ∈ Icc lo hi := ⟨min_le_max, le_rfl⟩
  have hB : c₃.toSpaceTime (q₃, ⟨τ, hJc₃ hτJ⟩) = c'.toSpaceTime (b', ⟨τ, hJc' hτJ⟩) :=
    regularChart_worldline_eq_of_eq hTI c₃ c' hJc₃ hJc' (hO₃ (hJ₃ hloJ)) (hO₃ (hJ₃ hhiJ))
      (hO' (hJ hloJ)) (hO' (hJ hhiJ)) h5J hτJ (hA.trans (hc''5.trans hx₁.symm))
  refine ⟨hxt, c₃, q₃, ⟨τ, hJc₃ hτJ⟩, h₁₃, q', ?_, hB.trans hcx, hend₃, hq'c, hq'0⟩
  change uIcc (τ : ℝ) (-1 / 2) ⊆ c₃.times
  rw [uIcc_of_le hτw.2.le]
  exact (Icc_subset_Icc (by linarith) le_rfl).trans hsub₃

end RicciFlow.Bamler.Structure
