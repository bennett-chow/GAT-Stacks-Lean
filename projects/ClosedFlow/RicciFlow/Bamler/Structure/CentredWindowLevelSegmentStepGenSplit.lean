/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentLiftGenSplit

/-! # (SL-1-Gen) the level-segment step over a path child and a lift-displacement child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (SL-1) `CentredWindowLevelSegmentStepStatementGen E n`
(`CentredWindowLevelSegmentLiftGenSplit.lean`), job J396.

`centredWindowLevelSegmentStepGen_of_children` proves (SL-1) over

* (ST-a) `CentredWindowLevelSegmentPathStatementGen`: near `w'`, two regular level points of the
  time-`τ` slice are joined by a continuous level path `γ` (the constant-speed segment in a flat
  ball of `ℛ_τ` where `{u' = 0}` is convex) of length `ℓ < 1`, which is `ℓ`-Lipschitz in every
  regular chart: if `c'(b, τ) = γ(t)`, then for `s` near `t`, `γ(s) = c'(b'', τ)` with
  `d_{g'(τ)}(b, b'') ≤ |s - t| ℓ`;
* (ST-b) `WindowChartLiftDisplacementStatementGen`: a regular chart `c'` over `[τ, -1/2]`
  (`τ < -1/2`) whose time-`(-1/2)` point at `b` is `c(qs, -1/2)` moves lifts by at most the
  `g'(τ)`-distance: for `b''` `g'(τ)`-close to `b`, `c'(b'', -1/2) = c(q'', -1/2)` with `q''` in
  the component of `qs` and `d_{g(-1/2)}(qs, q'') ≤ d_{g'(τ)}(b, b'')` (slice local isometries
  of both charts at `-1/2`, `g'(τ) = g'(-1/2)` from `Rm = 0` before `-1/2`);
* (SR-3-Gen) `CentredWindowTimeLinkStatementGen` (J362), which makes `q''` a level point.

The glue: a lift `qs` of `γ(t)` through the chart `c'` of `windowLevelLiftGen`; (ST-a) in `c'`
gives `b''` over `γ(s)` with `d_{g'(τ)}(b, b'') ≤ |s - t| ℓ < ε`; (ST-b) gives `q''`; the time
link gives `yinf(q'') = u'(γ(s)) = 0`.

## Refutation pass

* `n = 2` (`Fin 0`): the level conditions are empty; (ST-a) is the segment in a flat disc of `ℛ_τ`,
  (ST-b) the local isometry of surfaces.
* (ST-a) is quantified over every regular chart through `γ(t)`: true because every slice map is a
  local isometry onto `(X_τ, d_τ)` (`RegularChart.localIsometry`) and `γ` is `ℓ`-Lipschitz for
  `d_τ` (segment in a flat chart), and `γ(s)` stays in the open chart image for `s` near `t`.
* (ST-b) without the time `τ < -1/2` is false (the metric changes after `-1/2`); it holds with
  equality for `b''` close to `b`, and `c'.dim = n` follows from `c.dim = n`
  (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`).
* No use of `hLim`, CSR, curvature decay, `hstar`, `NashRowOriginalRadius*`, A-Gen, M-Gen.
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

/-- **Child (ST-a of (SL-1)): short level segments near `w'`, Lipschitz in every chart**
(Bamler III lines 7137–7143). Under the binders of (SL-1): some neighbourhood `U` of `w'` is such
that any two regular level points `x₀, x ∈ U` at the time `τ` of `w'` are joined by a continuous
`γ : ℝ → ℛ` with `γ 0 = x₀`, `γ 1 = x`, `γ([0, 1])` in the time-`τ` level set, and a number
`0 ≤ ℓ < 1` such that for every regular chart `c'` with `c'(b, τ) = γ(t)`, `t ∈ [0, 1]`, there is
`δ > 0` with: each `γ(s)`, `s ∈ [0, 1]`, `|s - t| < δ`, is `c'(b'', τ)` with
`d_{g'(τ)}(b, b'') ≤ |s - t| ℓ`.

*TeX.* The level segment `[x₀, x]` in a flat ball of `ℛ_τ`.

*Why true.* Take a regular chart `c_w` at `w'` (dimension `n`: it meets flow-out points, `hw'cl`)
and `U` the `c_w`-image of a product of a small `g_w(τ)`-ball `B` around the base point (flat by
`hRm`, convex, diameter `< 1`) with times. `u' ∘ c_w(·, τ)` has zero Hessian
(`IsPastSpacetimeSplittingGen`), so it is affine in flat coordinates and `{u' = 0} ∩ B` is convex;
`γ` is the constant-speed segment (extended constantly), `ℓ = d(x₀, x) < 1`, so
`d_{g_w(τ)}(γ t, γ s) ≤ |s - t| ℓ`, hence `d_τ(γ t, γ s) ≤ |s - t| ℓ` for `s` near `t` (slice local
isometry of `c_w`). For any chart `c'` through `γ(t)` at `τ`, the open chart image and continuity
of `γ` and of the chart inverse put `γ(s) = c'(b'', τ)` with `b''` in the local-isometry
neighbourhood of `b` (`RegularChart.localIsometry`), so `d_{g'(τ)}(b, b'') = d_τ(γ t, γ s)`.
*Size.* 120–170 (flat convex ball and segment 70–100, chart transfer 40–60). -/
def CentredWindowLevelSegmentPathStatementGen (E : Type uE) [NormedAddCommGroup E]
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
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ (c' : R.flow.RegularChart) (b : c'.Carrier)
            (hτ' : ((w' : R.flow.SpaceTime).time : ℝ) ∈ c'.times),
            c'.toSpaceTime (b, ⟨_, hτ'⟩) = (γ t : R.flow.SpaceTime) →
            ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ → ∃ b'' : c'.Carrier,
              c'.toSpaceTime (b'', ⟨_, hτ'⟩) = (γ s : R.flow.SpaceTime) ∧
              riemannianEDistOf (c'.metric ((w' : R.flow.SpaceTime).time : ℝ)) b b'' ≤
                ENNReal.ofReal (|s - t| * ℓ)

/-- **Child (ST-b of (SL-1)): chart transport moves lifts by at most the chart distance**
(Bamler III lines 7137–7143: `F_τ` is a local isometry). Let `R.flow` have `Rm = 0` on
`n`-dimensional charts before `-1/2` (`hRm`), `c` a chart of dimension `n` containing the time
`-1/2`, `τ < -1/2`, and `c'` a chart over `[τ, -1/2]` with `c'(b, -1/2) = c(qs, -1/2)`. Then some
`ε > 0` is such that every `b''` with `d_{g'(τ)}(b, b'') < ε` has `c'(b'', -1/2) = c(q'', -1/2)`
for some `q''` in the component of `qs` with `d_{g(-1/2)}(qs, q'') ≤ d_{g'(τ)}(b, b'')`.

*TeX.* Worldlines are slice isometries on the flat window, so the lift map
`b'' ↦ q''` is a local isometry `(c', g'(τ)) → (c, g(-1/2))`.

*Why true.* `c'.dim = n` (`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`), so `g'(τ) = g'(-1/2)`
on `c'` (`Ric = 0` on `[τ, -1/2)`, as in `windowChartMetricConstancyGen` with `-5/8` replaced by
`τ`). The transition `Φ = c(·, -1/2)⁻¹ ∘ c'(·, -1/2)` is defined and continuous on an open
neighbourhood of `b` (open chart image), `Φ b = qs`. Shrink it to a connected open `W` inside
the local-isometry neighbourhoods of `b` (for `c'` at `-1/2`) and `Φ⁻¹` of that of `qs` (for `c` at
`-1/2`); then `d_{g(-1/2)}(qs, Φ b'') = d_{-1/2}(·, ·) = d_{g'(-1/2)}(b, b'') = d_{g'(τ)}(b, b'')`
on `W`, and `Φ(W)` is connected and contains `qs`. Take `ε` with `B_{g'(τ)}(b, ε) ⊆ W` (Riemannian
balls form a neighbourhood basis).
*Size.* 80–130 (metric constancy at `τ` 20–30, transition and isometry 60–100). -/
def WindowChartLiftDisplacementStatementGen (n : ℕ) : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))),
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ (c : R.flow.RegularChart) (hq : (-1 / 2 : ℝ) ∈ c.times), c.dim = n →
    ∀ τ : ℝ, τ < -1 / 2 → ∀ (c' : R.flow.RegularChart) (b : c'.Carrier) (_hτ : τ ∈ c'.times)
      (h₁ : (-1 / 2 : ℝ) ∈ c'.times), uIcc τ (-1 / 2) ⊆ c'.times →
    ∀ qs : c.Carrier, c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (qs, ⟨-1 / 2, hq⟩) →
      ∃ ε > 0, ∀ b'' : c'.Carrier, riemannianEDistOf (c'.metric τ) b b'' < ENNReal.ofReal ε →
        ∃ q'' : c.Carrier, c'.toSpaceTime (b'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q'', ⟨-1 / 2, hq⟩) ∧
          q'' ∈ connectedComponent qs ∧
          riemannianEDistOf (c.metric (-1 / 2)) qs q'' ≤ riemannianEDistOf (c'.metric τ) b b''

/-! ## The glue -/

/-- **(SL-1) over (ST-a), (ST-b) and the time link (SR-3-Gen)** (Bamler III lines 7137–7143).
A lift `qs` of `γ(t)` comes with a chart `c'` over `[τ, -1/2]`, `c'(b, τ) = γ(t)`; (ST-a) in `c'`
puts `γ(s) = c'(b'', τ)` with `d_{g'(τ)}(b, b'') ≤ |s - t| ℓ < ε`, (ST-b) gives `q''` with
`c'(b'', -1/2) = c(q'', -1/2)` and `d(qs, q'') ≤ |s - t| ℓ`, and the time link gives
`yinf(q'') = u'(γ(s)) = 0`. -/
theorem centredWindowLevelSegmentStepGen_of_children {n : ℕ}
    (ha : CentredWindowLevelSegmentPathStatementGen.{u} E n)
    (hb : WindowChartLiftDisplacementStatementGen.{u} n)
    (hT : CentredWindowTimeLinkStatementGen.{u} E n) :
    CentredWindowLevelSegmentStepStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨U, hU, hpath⟩ := ha hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  refine ⟨U, hU, fun x₀ x hx₀U hxU hx₀t hxt hx₀l hxl => ?_⟩
  obtain ⟨γ, ℓ, hγc, hℓ0, hℓ1, hγ0, hγ1, hγL, hγlip⟩ :=
    hpath x₀ x hx₀U hxU hx₀t hxt hx₀l hxl
  refine ⟨γ, ℓ, hγc, hℓ0, hℓ1, hγ0, hγ1, hγL, fun t ht qs hqs => ?_⟩
  obtain ⟨c', b, hτ', h₁, hI, hbx, hbase, hcc, -⟩ := hqs
  obtain ⟨δ₁, hδ₁, hlip⟩ := hγlip t ht c' b hτ' hbx
  obtain ⟨ε, hε, hdisp⟩ := hb R hRm c hq hcd _ hw't.2 c' b hτ' h₁ hI qs hbase
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun r hr hrt => ?_⟩
  obtain ⟨b'', hb''x, hb''d⟩ := hlip r hr (hrt.trans_le (min_le_left _ _))
  have hlt : riemannianEDistOf (c'.metric ((w' : R.flow.SpaceTime).time : ℝ)) b b'' <
      ENNReal.ofReal ε := by
    refine hb''d.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
    calc |r - t| * ℓ ≤ |r - t| * 1 := mul_le_mul_of_nonneg_left hℓ1.le (abs_nonneg _)
      _ = |r - t| := mul_one _
      _ < ε := hrt.trans_le (min_le_right _ _)
  obtain ⟨q'', hq''b, hq''cc, hq''d⟩ := hdisp b'' hlt
  have hIcc : Icc ((w' : R.flow.SpaceTime).time : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le hw't.2.le]
    exact hI
  refine ⟨q'', ⟨c', b'', hτ', h₁, hI, hb''x, hq''b, ?_, fun a => ?_⟩, hq''d.trans hb''d⟩
  · rw [connectedComponent_eq hcc]
    exact hq''cc
  · rw [← hT hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
      hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
      hhe ξ hξ u' Ψ htie' hS q'' c' b'' _ hτ' h₁ hw't hIcc hq''b a, hb''x]
    exact (hγL r hr).2 a

end RicciFlow.Bamler.Structure
