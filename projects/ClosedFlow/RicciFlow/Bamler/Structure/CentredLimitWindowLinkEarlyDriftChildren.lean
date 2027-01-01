/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkDriftChildren

/-! # Children of (κ1b-2), the early drift: `C²` decay of the rate and integration

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (`Lem_conv_P_star`,
`Thm_limit_from_strong_splitting`). The frozen (κ1b-2) `CentredLimitWindowLinkEarlyDriftStatement`
(`CentredLimitWindowLinkDriftChildren.lean`) is closed by
`centredLimitWindowLinkEarlyDrift_of_children` over two children with its binders. Write
`uₙ(σ)` for the normalized coordinate `a` of row `φ(κ κ' ψ n)` at row time `T + σ` at the fixed
point `Lc.chart n x`, and `J_ε = [-5/8, -1/2 - ε]`.

* (κ1b-2-i) `CentredLimitWindowLinkRateDecayStatement`: every family of time derivatives of `uₙ`
  on `J_ε` tends to `0` uniformly (the `C²` convergence, `Δyₙ → 0` along the worldline).
* (κ1b-2-ii) `CentredLimitWindowLinkRateStatement`: `uₙ` is eventually differentiable on `J_ε`
  (the heat equation of the rows).

Integration (the parent): the mean value inequality
(`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) on `J_ε`, of length `< 1/8`.

## Refutation pass

(κ1b-2-i) quantifies over **every** derivative family `Dr`; derivatives within the nontrivial
interval `J_ε` are unique (`uniqueDiffOn_Icc`), so `Dr n s = ∂_σ uₙ(s) = (Bₙ Δyₙ)_a` and the claim
is the `C²` decay, not a property of a chosen `Dr`. It does not assert differentiability (for
non-differentiable `uₙ` the hypothesis is void), which is (κ1b-2-ii)'s job, so the two are
independent. `ε > 0` keeps `J_ε` strictly before the pole time, where `∇²y∞ = 0`.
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

/-! ## The children -/

/-- **Child (κ1b-2-i): the time derivative of the coordinates decays on `J_ε`** (Bamler III lines
7127–7131; `∇²y∞ = 0` on `ℛ_{(-∞,-1/2)}`). The binders of (κ1b-2). For every `Dr` which is
eventually a derivative of `uₙ` within `J_ε` at the points of `J_ε`: for every `η > 0`, eventually
`|Dr n s| ≤ η` on `J_ε`.

*Route.* `Dr n s = (Bₙ Δyₙ)_a` at `(T + s, Lc.chart n x)` (uniqueness of derivatives within
`J_ε`, and `CentredPastRows.heat`). By the reach and the proved forward transport
(`limitRowWorldlineForwardTransport`, on a window chart of `x`), these points converge within `C`
to the worldline of `x` over `J_ε`, a compact subset of `ℛ_{(-3/4,-1/2)}`. There the normalized
coordinates converge in `C²_loc` along every further subsequence (interior parabolic estimates
under the curvature-radius floor, as in the route of `CentredLimitTieSpaceTimeStatement`), to a
limit with `∇²y∞ = 0`; so `sup_{J_ε} |Bₙ Δyₙ| → 0` along every further subsequence, hence along
the sequence. Size: 300–400.

*Refute verdict.* True; see the module docstring for the quantifier over `Dr`. Not vacuous (flat
rows, linear `y`: `Dr = 0`). Risk: the uniform bound on `Bₙ` (from the normalization `h.split`)
is used to pass from `Δyₙ → 0` to `(Bₙ Δyₙ)_a → 0`. -/
def CentredLimitWindowLinkRateDecayStatement (E : Type uE) [NormedAddCommGroup E]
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
        ∀ a, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ Dr : ℕ → ℝ → ℝ,
          (∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            HasDerivWithinAt
              (fun σ => centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + σ)
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x))
              (Dr n s) (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s) →
          ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε), |Dr n s| ≤ η

/-- **Child (κ1b-2-ii): the coordinates are differentiable in time on `J_ε`** (the heat equation
`CentredPastRows.heat`, `CentredPastRows.smooth`). The binders of (κ1b-2). There is `Dr` with,
eventually, `HasDerivWithinAt uₙ (Dr n s) J_ε s` for `s ∈ J_ε`.

*Route.* Row times `T + s`, `s ∈ J_ε`, lie in `[zₙ - 1/8, zₙ - ε] ⊆` the heat window of the rows
(`T = zₙ + 1/2`), where `yₙ` is smooth in time (`h.smooth`), so `σ ↦ yₙ(T + σ, Lc.chart n x)` is
differentiable; `centredPoleCoords` is an affine image (`Bₙ (yₙ - yₙ(zₙ, pₙ))`). Take
`Dr n s` its derivative. Size: 80–150.

*Refute verdict.* True, only regularity of the rows at times inside the heat window. Not vacuous.
Junk: `centredPoleCoords` is used only at times in the smooth window. -/
def CentredLimitWindowLinkRateStatement (E : Type uE) [NormedAddCommGroup E]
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
        ∀ a, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∃ Dr : ℕ → ℝ → ℝ,
          ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            HasDerivWithinAt
              (fun σ => centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + σ)
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x))
              (Dr n s) (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) s

/-! ## The assembly -/

/-- **(κ1b-2) over (κ1b-2-i) and (κ1b-2-ii).** With `|Dr n s| ≤ η` on `J_ε`, the mean value
inequality gives `|uₙ(-1/2 - ε) - uₙ(-5/8)| ≤ η (1/8 - ε) < η`. -/
theorem centredLimitWindowLinkEarlyDrift_of_children
    (h1 : CentredLimitWindowLinkRateDecayStatement.{u} E)
    (h2 : CentredLimitWindowLinkRateStatement.{u} E) :
    CentredLimitWindowLinkEarlyDriftStatement.{u} E := by
  intro _ hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8
  obtain ⟨Dr, hDr⟩ := h2 hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS
    hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8
  have hdec := h1 hEps hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS
    hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8 Dr hDr
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [hDr, hdec η hη] with n hd hb
  have hm : (-5 / 8 : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε) := ⟨le_rfl, by linarith⟩
  have he : (-1 / 2 - ε : ℝ) ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε) := ⟨by linarith, le_rfl⟩
  have hmv := (convex_Icc (-5 / 8 : ℝ) (-1 / 2 - ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => by simpa [Real.norm_eq_abs] using hb s hs) hm he
  rw [Real.dist_eq, sub_zero]
  simp only [Real.norm_eq_abs] at hmv
  have hlen : |(-1 / 2 - ε) - (-5 / 8 : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  calc _ ≤ η * |(-1 / 2 - ε) - (-5 / 8 : ℝ)| := hmv
    _ < η * 1 := by gcongr
    _ = η := mul_one η

end RicciFlow.Bamler.Structure
