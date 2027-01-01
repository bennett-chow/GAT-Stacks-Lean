/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyChildren

/-! # Children of (κ1b), the vanishing drift of the coordinates along a window link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (`Lem_conv_P_star`,
`Thm_limit_from_strong_splitting`); Bamler III Prop 12.21 (derivative bounds of splitting maps);
Bamler II Theorem 9.31. The frozen (κ1b) `CentredLimitWindowLinkDriftStatement`
(`CentredLimitWindowFiberConstancyChildren.lean`) is closed by
`centredLimitWindowLinkDrift_of_children` over two children, with the binders of (κ1b). Write
`uₙ(s)` for the normalized coordinate `a` of row `φ(κ κ' ψ n)` at row time `T + s` at the chart
point `Lc.chart n x` (a fixed manifold point; the rows are Ricci flows on a fixed manifold).

* (κ1b-1) `CentredLimitWindowLinkTimeLipschitzStatement`: `uₙ` is eventually `K`-Lipschitz on
  `[-5/8, -1/2]`, uniformly in `n` (the end `-1/2` included).
* (κ1b-2) `CentredLimitWindowLinkEarlyDriftStatement`: for each `ε ∈ (0, 1/8)`,
  `uₙ(-1/2 - ε) - uₙ(-5/8) → 0` (strictly before the pole time).

Glue: `|uₙ(-1/2) - uₙ(-5/8)| ≤ K ε + |uₙ(-1/2 - ε) - uₙ(-5/8)|`; take `ε` small, then `n` large.
The split isolates the endpoint `-1/2`, where the limit identities (`∇²y∞ = 0`, `∂_t y∞ = 0`) are
not available, from the open window, where they are.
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

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ1b-1): the coordinates along a link are uniformly Lipschitz in time up to the
pole time** (Bamler III Prop 12.21 and `Lem_conv_P_star`; Bamler II 9.31). The binders of (κ1b).
There is `K` with, eventually, `|uₙ(s) - uₙ(s')| ≤ K |s - s'|` for `s, s' ∈ [-5/8, -1/2]`.

*Route.* `∂_s uₙ = (Bₙ Δyₙ)_a` at the fixed point `Lc.chart n x` (`CentredPastRows.heat`, row
times `T + s ∈ [zₙ - 1/8, zₙ] ⊆` the heat window). By the reach and (κ1a)'s transport, these
points follow the link worldline `c'(b, s)`, `s ∈ [-5/8, -1/2]`, a compact subset of `ℛ` (both
ends regular; `-1/2` is an interior time of `c`); the rows have a curvature-radius floor on a
fixed parabolic neighbourhood of it, and the coordinates are locally bounded there (they
converge, by the tie and the coordinate limit), so interior parabolic estimates bound
`|∇²yₙ|`, hence `|Δyₙ|`, uniformly. Size: 300–400.

*Refute verdict.* True; only a bound, no limit identity, is claimed at the end `-1/2`, where the
rows are regular (`h.regular` covers `[zₙ - δₙ⁻¹, zₙ + 100]`). Not vacuous (flat rows, linear
`y`: `K = 0`). Quantifiers: `K` before `n`; along the whole subsequence `κ κ' ψ`, which the
uniform estimate allows. Junk: `centredPoleCoords` at times in the smooth window only. -/
def CentredLimitWindowLinkTimeLipschitzStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∀ a, ∃ K : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ∀ s' ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          |centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) -
            centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s')
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)| ≤ K * |s - s'|

/-- **Child (κ1b-2): the drift vanishes strictly before the pole time** (Bamler III lines
7127–7131: `Lem_conv_P_star`, and `∇²y∞ = 0`, `∂_t y∞ = 0` on `ℛ_{(-∞,-1/2)}` from
`Thm_limit_from_strong_splitting`). The binders of (κ1b). For `ε ∈ (0, 1/8)`,
`uₙ(-1/2 - ε) - uₙ(-5/8) → 0`.

*Route.* `x ∈ S` survives `(-3/4, -1/2)`, so by the reach and the proved forward transport
(`limitRowWorldlineForwardTransport`, on a window chart of `x`) the points `Lc.chart n x` follow
the worldline of `x` over `[-5/8, -1/2 - ε]`, a compact subset of `ℛ_{(-∞,-1/2)}`. There the
normalized coordinates converge in `C²` along every further subsequence to a limit with
`∇²y∞ = 0`, so `Δyₙ → 0` uniformly along these points, and `uₙ(-1/2 - ε) - uₙ(-5/8) =
∫ (Bₙ Δyₙ)_a → 0`; every subsequence has such a further subsequence. Size: 350–450; planned split:
(i) uniform `C²` convergence of the coordinates on compact subsets of `ℛ_{(-3/4,-1/2)}` along
within-`C` convergent points (the space-time limit of `CentredLimitTieSpaceTimeStatement`'s route),
(ii) the integral of the heat equation.

*Refute verdict.* True; the window `[-5/8, -1/2 - ε]` stays strictly inside the past splitting
region, where the identities hold at every slice. Not vacuous (flat rows, linear `y`: drift `0`).
The link binder is not needed for the truth (window points survive the open window); it is kept
for the parent's binder list. Attempted counterexample: a coordinate that is time-dependent near
`-1/2` only (e.g. drift concentrated in `[-1/2 - ε/2, -1/2]`) is excluded here by the margin and
handled by (κ1b-1). -/
def CentredLimitWindowLinkEarlyDriftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∀ a, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → Tendsto (fun n =>
          centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + (-1 / 2 - ε))
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) -
            centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + -5 / 8)
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x)) atTop (𝓝 0)

/-! ## The assembly -/

/-- **(κ1b) over (κ1b-1) and (κ1b-2).** For `η > 0` take `ε = min (1/16) (η / (2 (|K| + 1)))`;
eventually the early drift is `< η/2` and the last piece is `≤ K ε < η/2`. -/
theorem centredLimitWindowLinkDrift_of_children
    (h1 : CentredLimitWindowLinkTimeLipschitzStatement.{u} E)
    (h2 : CentredLimitWindowLinkEarlyDriftStatement.{u} E) :
    CentredLimitWindowLinkDriftStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨K, hK⟩ := h1 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  have hE := h2 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  set u : ℕ → ℝ → ℝ := fun n s =>
    centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
      ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s) (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) with hu
  have ht : ∀ n, (z (φ ((κ ∘ κ' ∘ ψ) n))).time =
      (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + -1 / 2 := fun n => by
    change _ = (z (φ ((κ ∘ κ' ∘ ψ) n))).time + 1 / 2 + -1 / 2
    ring
  have hmain : Tendsto (fun n => u n (-1 / 2) - u n (-5 / 8)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := min (1 / 16) (η / (2 * (|K| + 1))) with hεdef
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
    have hε1 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεK : |K| * ε < η / 2 := by
      have h3 : ε ≤ η / (2 * (|K| + 1)) := min_le_right _ _
      have h4 : |K| * ε ≤ |K| * (η / (2 * (|K| + 1))) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg K)
      have h5 : |K| * (η / (2 * (|K| + 1))) < η / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg K]
      linarith
    have hE' := (Metric.tendsto_nhds.1 (hE ε hε0 hε1)) (η / 2) (by linarith)
    filter_upwards [hE', hK] with n hn hKn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hs1 : (-1 / 2 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by norm_num, le_rfl⟩
    have hs2 : (-1 / 2 - ε : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2) := ⟨by linarith, by linarith⟩
    have hl1 := hKn _ hs1 _ hs2
    have hab : |(-1 / 2 : ℝ) - (-1 / 2 - ε)| = ε := by
      rw [show (-1 / 2 : ℝ) - (-1 / 2 - ε) = ε by ring, abs_of_pos hε0]
    rw [hab] at hl1
    have hKε : K * ε ≤ |K| * ε := mul_le_mul_of_nonneg_right (le_abs_self K) hε0.le
    have htri : |u n (-1 / 2) - u n (-5 / 8)| ≤
        |u n (-1 / 2) - u n (-1 / 2 - ε)| + |u n (-1 / 2 - ε) - u n (-5 / 8)| := by
      rw [show u n (-1 / 2) - u n (-5 / 8) =
        (u n (-1 / 2) - u n (-1 / 2 - ε)) + (u n (-1 / 2 - ε) - u n (-5 / 8)) by ring]
      exact abs_add_le _ _
    have hn' : |u n (-1 / 2 - ε) - u n (-5 / 8)| < η / 2 := hn
    linarith
  refine hmain.congr fun n => ?_
  simp only [hu]
  rw [← ht]

end RicciFlow.Bamler.Structure
