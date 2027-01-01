/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutLocalRebaseGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelSliceConnectedGenProof
import RicciFlow.Bamler.Structure.CentredWindowLevelSliceReachClopenGenSplit
import RicciFlow.Bamler.Structure.CentredWindowLevelFlowOutMeetGenSplit

/-! # (SB-2-Gen) the level-segment lift over a step child and a limit child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (SB-2) `CentredWindowLevelSegmentLiftStatementGen E n`
(`CentredWindowLevelFlowOutLocalRebaseGenSplit.lean`), job J385.

`centredWindowLevelSegmentLiftGen_of_children` proves (SB-2) over

* (SL-1) `CentredWindowLevelSegmentStepStatementGen`: near `w'`, two level points of the time-`τ`
  slice are joined by a continuous level path `γ : [0, 1] → ℛ_τ` of length `ℓ < 1` (the
  constant-speed segment in a flat ball where `{u' = 0}` is convex), along which lifts move at
  rate `ℓ`: a lift `q*` of `γ(t)` has, for `s` near `t`, a lift `q''` of `γ(s)` with
  `d_{g(-1/2)}(q*, q'') ≤ |s - t| ℓ` (local isometry `F_τ`);
* (SL-2) `CentredWindowLevelLiftLimitStatementGen`: at any window time `t`, a limit of lifted
  regular time-`t` points with lifts in closed balls `B̄(q₀, ρ_k)`, `ρ_k → ρ`, is lifted by a
  point of `B̄(q₀, ρ)` (`hfib` compactness, `hsurv` survival, worldline uniqueness). It is stated
  for arbitrary sequences and any window time (reusable at `-5/8`);
* (SR-3-Gen) `CentredWindowTimeLinkStatementGen` (J362), only for `u'(x₀) = yinf(q₀) = 0`.

The glue is the continuation argument on `[0, 1]`: the set of parameters `t` such that `γ(t)` has a
lift in `B̄(q₀, t ℓ)` contains `0`, is closed (SL-2) and right-open (SL-1, triangle inequality),
so contains `1`; and `ℓ < 1`.

The qualitative local section (SB-1, J381) carries no displacement rate, so it cannot give the
bound `d(q₀, q') < 1`; (SL-1) is its quantitative form along the segment.

## Refutation pass

* `n = 2` (`Fin 0`): the level conditions are empty; (SL-1) is the segment in a flat disc of `ℛ_τ`
  and the lift through the local isometry of surfaces; (SL-2) keeps its content.
* (SL-1) without the rate is not enough (lifts could jump by `≈ 1` at each step); without `ℓ < 1`
  the conclusion `q' ∈ B(q₀, 1)` fails for long segments.
* (SL-2) without `hfib` is false (the toy `Checks/ClaudeC/WindowSurvivorClosedToyRefute001.lean`
  removes a point of `Σ⁰`, so a sequence of lifts escapes); with `hfib`, closed balls of finite
  radius around `q₀` meet `Σ⁰` in a compact set (finite distance inside the component of `q`).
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

/-- **A level lift at time `t`**: `x` is the time-`t` point of a regular chart over `[t, -1/2]`
whose point at `-1/2` is `c(q', -1/2)`, with `q'` a level point (`yinf(q') = 0`) of the connected
component of `q` (the clauses of `windowLevelFlowOutGen` and of the (SB-2) conclusion). -/
def windowLevelLiftGen {I : Set ℝ} {F : MetricFlow.{u} I} {k : ℕ} (c : F.RegularChart)
    (hq : (-1 / 2 : ℝ) ∈ c.times) (q : c.Carrier) (yinf : Fin k → c.Carrier → ℝ) (t : ℝ)
    (x : F.SpaceTime) (q' : c.Carrier) : Prop :=
  ∃ (c' : F.RegularChart) (b : c'.Carrier) (ht : t ∈ c'.times) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
    uIcc t (-1 / 2) ⊆ c'.times ∧ c'.toSpaceTime (b, ⟨t, ht⟩) = x ∧
    c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) ∧
    q' ∈ connectedComponent q ∧ ∀ a, yinf a q' = 0

/-- **Child (SL-1 of (SB-2)): short level paths near `w'` with lifts moving at rate `ℓ`**
(Bamler III lines 7137–7143). Under the binders of (SB-2): some neighbourhood `U` of `w'` is such
that any two regular level points `x₀, x ∈ U` at the time `τ` of `w'` are joined by a continuous
`γ : ℝ → ℛ` with `γ 0 = x₀`, `γ 1 = x`, `γ([0, 1])` in the time-`τ` level set, and a number
`0 ≤ ℓ < 1` such that every lift `q*` of a point `γ(t)`, `t ∈ [0, 1]`, has a `δ > 0` for which each
`γ(s)`, `s ∈ [0, 1]`, `|s - t| < δ`, has a lift `q''` with `d_{g(-1/2)}(q*, q'') ≤ |s - t| ℓ`.

*TeX.* Lift the level segment `[x₀, x]` through the local isometry `F_τ`.

*Why true.* Take `U` with time-`τ` part in a flat ball of `ℛ_τ` around `w'` of diameter `< 1`
(`hRm`; the chart at `w'` has dimension `n` since it meets flow-out points, `hw'cl`) in which
`{u' = 0}` is convex (`IsPastSpacetimeSplittingGen.identities`: `Hess u' = 0`); `γ` is the
constant-speed segment (extended constantly), `ℓ = d_τ(x₀, x)`. Near a lift `q*` of `γ(t)`,
`F_τ` maps `Σ⁰ ∩ B(q*, ε)` isometrically onto a level neighbourhood of `γ(t)` (`Rm = 0` before
`-1/2`: worldlines are slice isometries; (SB-1)'s argument with the metric kept); the inverse
image of `γ([t, s])` is a path of length `|s - t| ℓ` from `q*`, ending at a level point `q''` of
the component of `q` whose `hsurv` worldline ends at `γ(s)`.
*Size.* 150–220 (flat convex ball 60–90, quantitative local section 90–130); split there. -/
def CentredWindowLevelSegmentStepStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      ∃ U ∈ 𝓝 (w' : R.flow.SpaceTime), ∀ x₀ x : R.flow.regularPart,
        (x₀ : R.flow.SpaceTime) ∈ U → (x : R.flow.SpaceTime) ∈ U →
        (x₀ : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
        (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
        (∀ a, u' a (x₀ : R.flow.SpaceTime) = 0) → (∀ a, u' a (x : R.flow.SpaceTime) = 0) →
        ∃ (γ : ℝ → R.flow.regularPart) (ℓ : ℝ), Continuous γ ∧ 0 ≤ ℓ ∧ ℓ < 1 ∧
          γ 0 = x₀ ∧ γ 1 = x ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            ((γ t : R.flow.SpaceTime).time : ℝ) = (w' : R.flow.SpaceTime).time ∧
            ∀ a, u' a (γ t : R.flow.SpaceTime) = 0) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ qs : c.Carrier,
            windowLevelLiftGen c hq q yinf ((w' : R.flow.SpaceTime).time : ℝ)
              (γ t : R.flow.SpaceTime) qs →
            ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ → ∃ q'' : c.Carrier,
              windowLevelLiftGen c hq q yinf ((w' : R.flow.SpaceTime).time : ℝ)
                (γ s : R.flow.SpaceTime) q'' ∧
              riemannianEDistOf (c.metric (-1 / 2)) qs q'' ≤ ENNReal.ofReal (|s - t| * ℓ)

/-- **Child (SL-2 of (SB-2)): limits of lifted points are lifted** (Bamler III lines 7137–7143;
any window time `t`, e.g. `t = -5/8` of (SR-2c-Gen)).
Under the binders of (SB-2) before `w'`: at a window time `t`, if regular points `x_k → x_∞`
(`x_∞` at time `t`) have lifts `q_k` with `d_{g(-1/2)}(q₀, q_k) ≤ ρ_k` and `ρ_k → ρ`, then `x_∞`
has a lift `q'` with `d_{g(-1/2)}(q₀, q') ≤ ρ`.

*TeX.* `Σ⁰` is complete and `F_t` is continuous.

*Why true.* `q_k` lies in the component of `q` at finite distance from `q₀`, so in
`{yinf = 0} ∩ closure B(q, r)` for one `r`, compact by `hfib`; a subsequence converges to `q'`,
level (closed), in the component of `q` (closed), with `d(q₀, q') ≤ ρ` (continuity of the
distance). `hsurv` gives a chart `c'` over `[t, -1/2]` through `c(q', -1/2)`; eventually
`c(q_k, -1/2) = c'(b_k, -1/2)` with `b_k → b'`, so by worldline uniqueness
(`regularChart_worldline_eq_of_eq`) `x_k = c'(b_k, t) → c'(b', t)`, which is `x_∞` (Hausdorff).
*Size.* 120–180 (compactness 40–60, worldline limit 80–120). -/
def CentredWindowLevelLiftLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (xs : ℕ → R.flow.regularPart) (x : R.flow.regularPart),
      Tendsto xs atTop (𝓝 x) → ((x : R.flow.SpaceTime).time : ℝ) = t →
      ∀ (qs : ℕ → c.Carrier) (q₀ : c.Carrier) (ρ : ℕ → ℝ) (ρl : ℝ), Tendsto ρ atTop (𝓝 ρl) →
        (∀ k, windowLevelLiftGen c hq q yinf t (xs k : R.flow.SpaceTime) (qs k) ∧
          riemannianEDistOf (c.metric (-1 / 2)) q₀ (qs k) ≤ ENNReal.ofReal (ρ k)) →
        ∃ q' : c.Carrier, windowLevelLiftGen c hq q yinf t (x : R.flow.SpaceTime) q' ∧
          riemannianEDistOf (c.metric (-1 / 2)) q₀ q' ≤ ENNReal.ofReal ρl

/-! ## The glue -/

/-- **(SB-2) over (SL-1), (SL-2) and the time link (SR-3-Gen)** (Bamler III lines 7137–7143).
The time link puts `x₀` on `{u' = 0}`; along the path `γ` of (SL-1) the parameters `t` with a
lift of `γ(t)` in `B̄(q₀, t ℓ)` form a closed (SL-2), right-open (SL-1) subset of `[0, 1]`
containing `0`, hence all of `[0, 1]`; at `t = 1`, `d(q₀, q') ≤ ℓ < 1`. -/
theorem centredWindowLevelSegmentLiftGen_of_children {n : ℕ}
    (h1 : CentredWindowLevelSegmentStepStatementGen.{u} E n)
    (h2 : CentredWindowLevelLiftLimitStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSegmentLiftStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨U, hU, hstep⟩ := h1 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  have hlimit := h2 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS
  refine ⟨U, hU, fun x₀ c₁ b₁ τ₁ h₁₁ p₀ hx₀U hx₀t hI₁ hb₁ hbase₁ hcc₁ hlev₁ x hxU hxt hxl => ?_⟩
  have hτ₁ : (τ₁ : ℝ) = ((w' : R.flow.SpaceTime).time : ℝ) := by
    rw [← hx₀t, ← hb₁]
    rfl
  have hτw : (τ₁ : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := hτ₁ ▸ hw't
  have hx₀l : ∀ a, u' a (x₀ : R.flow.SpaceTime) = 0 := by
    intro a
    have hI₁' : Icc (τ₁ : ℝ) (-1 / 2) ⊆ c₁.times := by
      rw [← uIcc_of_le hτw.2.le]
      exact hI₁
    rw [← hb₁]
    exact (hT hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
      hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
      hhe ξ hξ u' Ψ htie' hS p₀ c₁ b₁ τ₁ τ₁.2 h₁₁ hτw hI₁' hbase₁ a).trans (hlev₁ a)
  obtain ⟨γ, ℓ, hγc, hℓ0, hℓ1, hγ0, hγ1, hγL, hγstep⟩ :=
    hstep x₀ x hx₀U hxU hx₀t hxt hx₀l hxl
  set τ : ℝ := ((w' : R.flow.SpaceTime).time : ℝ) with hτdef
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ q' : c.Carrier,
    windowLevelLiftGen c hq q yinf τ (γ t : R.flow.SpaceTime) q' ∧
      riemannianEDistOf (c.metric (-1 / 2)) p₀ q' ≤ ENNReal.ofReal (t * ℓ)}
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, p₀, ⟨c₁, b₁, hτ₁ ▸ τ₁.2, h₁₁, hτ₁ ▸ hI₁, ?_, hbase₁, hcc₁,
      hlev₁⟩, ?_⟩
    · have he : (⟨τ, hτ₁ ▸ τ₁.2⟩ : c₁.times) = τ₁ := Subtype.ext hτ₁.symm
      rw [he, hb₁, hγ0]
    · simp [riemannianEDistOf_self]
  have hSI : S ∩ Icc (0 : ℝ) 1 = S := inter_eq_left.2 fun t ht => ht.1
  have hclosed : IsClosed (S ∩ Icc (0 : ℝ) 1) := by
    rw [hSI]
    refine isClosed_of_closure_subset fun t ht => ?_
    obtain ⟨tk, htk, htkt⟩ := mem_closure_iff_seq_limit.1 ht
    have htI : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto htkt
      (Eventually.of_forall fun k => (htk k).1)
    choose qk hqk using fun k => (htk k).2
    obtain ⟨q', hq', hd⟩ := hlimit τ hw't (fun k => γ (tk k)) (γ t)
      ((hγc.tendsto t).comp htkt) (hγL t htI).1 qk p₀ (fun k => tk k * ℓ) (t * ℓ)
      (htkt.mul_const ℓ) hqk
    exact ⟨htI, q', hq', hd⟩
  have hopen : ∀ t ∈ S ∩ Ico (0 : ℝ) 1, S ∈ 𝓝[>] t := by
    intro t ht
    obtain ⟨⟨htI, qs, hqs, hd⟩, htIco⟩ := ht
    obtain ⟨δ', hδ', hδ⟩ := hγstep t htI qs hqs
    refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨min (t + δ') 1, ?_, fun r hr => ?_⟩
    · exact lt_min (by linarith) htIco.2
    · have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
      have hrt : |r - t| = r - t := abs_of_pos (by linarith [hr.1])
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨htI.1.trans hr.1.le, hr1⟩
      obtain ⟨q'', hq'', hd''⟩ := hδ r hrI (by
        rw [hrt]
        linarith [hr.2.trans_le (min_le_left _ _)])
      refine ⟨hrI, q'', hq'', ?_⟩
      calc riemannianEDistOf (c.metric (-1 / 2)) p₀ q''
          ≤ riemannianEDistOf (c.metric (-1 / 2)) p₀ qs +
            riemannianEDistOf (c.metric (-1 / 2)) qs q'' := riemannianEDistOf_triangle _ _ _ _
        _ ≤ ENNReal.ofReal (t * ℓ) + ENNReal.ofReal (|r - t| * ℓ) := add_le_add hd hd''
        _ = ENNReal.ofReal (r * ℓ) := by
          rw [← ENNReal.ofReal_add (mul_nonneg htI.1 hℓ0) (mul_nonneg (abs_nonneg _) hℓ0), hrt]
          ring_nf
  obtain ⟨-, q', ⟨c', b, hτ', h₁', hI', hb', hbase', hcc', hlev'⟩, hd⟩ :=
    IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed hS0 hopen ⟨zero_le_one, le_rfl⟩
  refine ⟨c', b, hτ', h₁', q', hI', ?_, hbase', hcc', hlev', ?_⟩
  · rw [hb', hγ1]
  · change riemannianEDistOf (c.metric (-1 / 2)) p₀ q' < ENNReal.ofReal 1
    calc riemannianEDistOf (c.metric (-1 / 2)) p₀ q' ≤ ENNReal.ofReal (1 * ℓ) := hd
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith)

/-- **(κ4-Gen) over (SL-1), (SL-2), the time link (SR-3-Gen), (M′-Gen) and (LC-Gen)**, through
J377's `centredLimitWindowLevelSurvivalGen_of_meetLeaves`: (SB-A) from (SB-2) and the time link
(J372), (SR-1-Gen) proved (J373), (SR-2-Gen) from (SB-2) (J375), (SB-2) from
`centredWindowLevelSegmentLiftGen_of_children`. -/
theorem centredLimitWindowLevelSurvivalGen_of_segmentStep {n : ℕ}
    (h1 : CentredWindowLevelSegmentStepStatementGen.{u} E n)
    (h2 : CentredWindowLevelLiftLimitStatementGen.{u} E n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n)
    (hM' : CentredWindowLevelComponentMeetStatementGen.{u} E n)
    (hLC : CentredWindowLevelCarrierComponentStatementGen.{u} E n) :
    CentredLimitWindowLevelSurvivalStatementGen.{u} E n :=
  have hL := centredWindowLevelSegmentLiftGen_of_children h1 h2 hT
  centredLimitWindowLevelSurvivalGen_of_meetLeaves
    (centredWindowLevelFlowOutSliceBoundedGen_of_children
      (centredWindowLevelFlowOutLocalRebaseGen_of_children hL hT))
    centredWindowLevelSliceConnectedGen (centredWindowLevelSliceReachClopenGen_of_segmentLift hL)
    hT hM' hLC

end RicciFlow.Bamler.Structure
