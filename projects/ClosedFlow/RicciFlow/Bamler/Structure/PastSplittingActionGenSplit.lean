/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowGradientLinesGenSplit

/-! # (S3′-Gen): the past slice action with `k` coordinates, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX 5331–5345, the spacetime clause line 5343,
`eq_y_infty_identities` lines 5336–5338, proof 5390–5434).

Target: (S3′-Gen) `PastSplittingActionStatementGen'`
(`CentredLimitWindowGradientLinesGenSplit.lean`, job J92), generic in `k`. It is closed here by
`pastSplittingActionGen'_of_children`, the port (`Fin 2 ↦ Fin k`) of the `n = 4` closer
`pastSplittingAction'_of_children`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean:168`), over one Gen child per
`n = 4` child, with the binders of (S3′-Gen):

* (S3′-a-Gen) `PastSliceActionCoreStatementGen'`: a slice action with the fields `regular`,
  `zero`, `add`, `lipschitz`, `shift` and the chart characterization by integral curves
  (`PastSliceActionCoreGen`). `n = 4`: PROVED (`pastSliceActionCore'`,
  `CentredLimitSpacetimeSplittingPastSliceCoreProof.lean:271`).
* (S3′-b-Gen) `PastSliceActionContinuityStatementGen'`: joint continuity on `ℝᵏ × ℛ_{<-1/2}`.
  `n = 4`: OPEN (`pastSliceActionContinuity'_of_children`,
  `CentredLimitSpacetimeSplittingPastSliceContinuityChildren.lean:271`, over
  `PastSliceChartFlowStatement'` :59).
* (S3′-c-Gen) `PastSliceActionChartStatementGen'`: the `chart` field. `n = 4`: OPEN
  (`pastSliceActionChart'_of_children`, `CentredLimitSpacetimeSplittingPastSliceChartChildren.lean
  :138`; c-i proved, c-ii from S3′-b, c-iii from S3′-b and c-iii-a
  `PastSliceActionSliceIsometryStatement`, `…PastSliceChartProof.lean:54`).
* (S3′-d-Gen) `PastChartTimeConstStatementGen'`: the `timeConst` field. PROVED here
  (`pastChartTimeConstGen'`, port of `pastChartTimeConst'`,
  `CentredLimitSpacetimeSplittingPastSplittingActionProof.lean:31`, 30 lines).

The fields `continuousOn_coord` and `identities` are hypotheses of (S3′-Gen)
(`PastChartIdentitiesGen'.toPastChartIdentitiesGen`).
`pastSplittingActionGen'_of_core_continuity_chart` is (S3′-Gen) over (a), (b), (c).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Operator (gradientFun)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Vocabulary

variable {I : Set ℝ}

/-- **The frozen identities from the repaired ones** (port of
`PastChartIdentities'.toPastChartIdentities`, `Fin 2 ↦ Fin k`): `HasDerivAt … 0` gives
`deriv … = 0`. -/
theorem PastChartIdentitiesGen'.toPastChartIdentitiesGen {F : MetricFlow.{u} I} {k : ℕ}
    {yinf : Fin k → F.SpaceTime → ℝ} (h : PastChartIdentitiesGen' F yinf) :
    PastChartIdentitiesGen F yinf :=
  ⟨h.1, fun c s hs hs' p l => (h.2.1 c s hs hs' p l).deriv⟩

/-- **The slice field `Σₐ vₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)` with `k` coordinates** (port of
`pastChartSliceField`, `Fin 2 ↦ Fin k`) on the carrier of a regular chart at a chart time `τ`. -/
def pastChartSliceFieldGen (F : MetricFlow.{u} I) {k : ℕ} (yinf : Fin k → F.SpaceTime → ℝ)
    (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times) (v : EuclideanSpace ℝ (Fin k))
    (p : c.Carrier) : TangentSpace (𝓡 c.dim) p :=
  ∑ a, v a • gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩))) p

/-- **The slice action without the spacetime fields, with `k` coordinates** (port of
`PastSliceActionCore`, `Fin 2 ↦ Fin k`): the fields `regular`, `zero`, `add`, `lipschitz`,
`shift` of `IsPastSpacetimeSplittingGen`, and the chart characterization: in a regular chart `c`
at an open time `τ < -1/2`, near `s = 0`, `Ψ_τ(s v, c(b, τ)) = c(γ(s), τ)` for an integral curve
`γ` through `b` of `pastChartSliceFieldGen`. -/
structure PastSliceActionCoreGen (F : MetricFlow.{u} I) {k : ℕ}
    (yinf : Fin k → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin k) → F.Slice t → F.Slice t) : Prop where
  /-- `ℛ_{<-1/2}` is invariant under the action. -/
  regular : ∀ x ∈ pastRegularPart F, ∀ v, pastSliceActionPointGen Ψ v x ∈ F.regularPart
  /-- The action law at `0`. -/
  zero : ∀ x ∈ pastRegularPart F, Ψ x.time 0 x.point = x.point
  /-- The action law. -/
  add : ∀ x ∈ pastRegularPart F, ∀ v w,
    Ψ x.time (v + w) x.point = Ψ x.time v (Ψ x.time w x.point)
  /-- Unit speed: `d_t(Ψ_v x, Ψ_w x) ≤ |v - w|`. -/
  lipschitz : ∀ x ∈ pastRegularPart F, LipschitzWith 1 fun v => Ψ x.time v x.point
  /-- `y∞ ∘ Ψ_v = y∞ + v`. -/
  shift : ∀ x ∈ pastRegularPart F, ∀ v (a : Fin k),
    yinf a (pastSliceActionPointGen Ψ v x) = yinf a x + v a
  /-- The chart characterization: the orbits are integral curves of `Σₐ vₐ ∇y∞ₐ`. -/
  integralCurve : ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.openTimes), τ < -1 / 2 →
    ∀ (b : c.Carrier) (v : EuclideanSpace ℝ (Fin k)), ∃ γ : ℝ → c.Carrier, γ 0 = b ∧
      IsMIntegralCurveAt γ (pastChartSliceFieldGen F yinf c hτ.1 v) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), pastSliceActionPointGen Ψ (s • v) (c.toSpaceTime (b, ⟨τ, hτ.1⟩)) =
        c.toSpaceTime (γ s, ⟨τ, hτ.1⟩)

end Vocabulary

/-! ## The children -/

/-- **Child (S3′-a-Gen): the slice action of `k` complete parallel gradients** (Bamler III
Theorem 15.50, line 5343; line 7131). With the binders of (S3′-Gen), there is a slice action `Ψ`
of `ℝᵏ` with `PastSliceActionCoreGen`.

*Why true.* At a time `t < -1/2` the slice manifolds carry `y∞` smooth (slice smoothness of
`PastChartIdentitiesGen'`, read through the chart slice maps) with orthonormal parallel
gradients; the lines of `PastSliceLinesGen` are calibrated lines of the slice metric, hence
integral curves of `∇y∞_l` (`calibratedLineIntegralCurve`, any dimension), so the `k` gradients
are complete; commuting complete flows (Lee Thm 9.42) give the action on each slice manifold,
extended by the identity off `ℛ_{<-1/2}`; `lipschitz` is `d_t ≤ d_{g_t}`, and the
characterization is `∂ᵥΦ · v = Σ vₐ ∇y∞ₐ` read in the chart. `k` enters only as the number of
coordinates. *Check.* `k = 0`: `Ψ = id` (the field is the empty sum `0`, `γ` constant, `shift`
over `Fin 0`). `k = 1`: the flow of the single parallel unit field `∇y∞`, complete by the lines.
*`n = 4` counterpart.* `PastSliceActionCoreStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean:114`), PROVED:
`pastSliceActionCore'` (`CentredLimitSpacetimeSplittingPastSliceCoreProof.lean:271`) over
`pastSliceActionCore'_of_children` (`…PastSliceCoreChildren.lean:299`). *Size.* Port of
`…PastSliceCoreChildren.lean` (387 lines) and `…PastSliceCoreProof.lean` (275 lines);
`IntegralCurveLocalPullStatement` / `integralCurveLocalPull` (`…CoreProof.lean:156`) is
dimension-free and reused unchanged; `ParallelGradientRadialActionStatement` (`…CoreProof.lean:46`,
110 lines) and `PastSliceGradientCompleteStatement'` (`…CoreProof.lean:195`, 75 lines) take
`Fin 2 ↦ Fin k`. -/
def PastSliceActionCoreStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∃ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ

/-- **Child (S3′-b-Gen): the slice action is jointly continuous on `ℝᵏ × ℛ_{<-1/2}`** (natural
topology; Bamler III Theorem 15.50, line 5343: `ℛ` splits off `ℝᵏ` as a Ricci flow spacetime;
line 7131). With the binders of (S3′-Gen), every `Ψ` with `PastSliceActionCoreGen` has the
`continuousOn` field of `IsPastSpacetimeSplittingGen`.

*Why true.* The characterization with the action law makes `s ↦ Ψ(s v, x)` the integral curve
of `Σ vₐ ∇y∞ₐ` on the slice manifold, so it determines `Ψ` on `ℛ_{<-1/2}`. In a chart
`∇^{g_τ} y∞ₐ` does not depend on `τ` (`∂_τ y∞ = 0` from the `HasDerivAt` clause, and
`∂_τ (g_τ(∇y, ·)) = -2 Ric(∇y, ·) = 0` since `∇y` is parallel), and chart transitions are time
independent (`IsHConcentrated`), so on a compact piece of an orbit the flow is, for nearby times,
the same ODE flow in product charts: joint continuity (smooth dependence of ODE flows on initial
data and parameters `v ∈ ℝᵏ`). `k` enters only as the parameter dimension.
*Check.* `k = 0`: `ℝ⁰ = {0}` and `zero` gives `Ψ_t(0, x) = x` on `ℛ_{<-1/2}`, so the map is
`(v, x) ↦ x`, continuous. `k = 1`: joint continuity of the flow of one complete time-independent
field. *`n = 4` counterpart.* `PastSliceActionContinuityStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean:125`), OPEN: closed by
`pastSliceActionContinuity'_of_children` (`…PastSliceContinuityChildren.lean:271`) over
`PastSliceChartFlowStatement'` (`…PastSliceContinuityChildren.lean:59`, S1 leaf 1). -/
def PastSliceActionContinuityStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin k) × R.flow.SpaceTime =>
        pastSliceActionPointGen Ψ q.1 q.2) (univ ×ˢ pastRegularPart R.flow)

/-- **Child (S3′-c-Gen): the slice action maps regular charts onto regular charts** (the `chart`
field of `IsPastSpacetimeSplittingGen`; Bamler III Theorem 15.50, line 5343; line 7131). With the
binders of (S3′-Gen), every `Ψ` with `PastSliceActionCoreGen` maps each regular chart, over its
open times `< -1/2`, onto a regular chart through a map of the carriers that is an isometry of
every chart slice.

*Why true.* By the time independence of (S3′-b-Gen): `S = Ψ_v(c_{τ₀}(M'))` is open in the slice
manifold at a time `τ₀` of `J = c.openTimes ∩ (-∞, -1/2)`, its points survive to every time of
`J`, and the flow-box chart `RegularChart.flowBox` over `S` and `J` with `f = Ψ_v ∘ c_{τ₀}`
satisfies the field; `Ψ_v` is the time-`1` flow of the parallel (hence Killing) field
`Σ vₐ ∇y∞ₐ`, so `f` pulls the flow-box metric back to `g_τ` and preserves length distances. If
`J` or the carrier is empty, `c' = c`, `f = id`. `k` enters only through `v ∈ ℝᵏ`.
*Check.* `k = 0`: `v = 0`, `Ψ_0 = id` on `ℛ_{<-1/2}` (`zero`; chart points at times `< -1/2` lie
in `ℛ_{<-1/2}`), so `c' = c`, `f = id`. `k = 1`: the flow box of one Killing field.
*`n = 4` counterpart.* `PastSliceActionChartStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean:139`), OPEN: closed by
`pastSliceActionChart'_of_children` (`…PastSliceChartChildren.lean:138`); c-i
`pastSliceActionWorldline` proved (`…PastSliceWorldlineProof.lean:239`), c-ii from S3′-b
(`…PastSliceChartProof.lean:264`), c-iii from S3′-b and c-iii-a
`PastSliceActionSliceIsometryStatement` (`…PastSliceChartProof.lean:54`, S1 leaf 2). -/
def PastSliceActionChartStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
    PastChartIdentitiesGen' R.flow yinf →
    (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLinesGen R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin k) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCoreGen R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin k)),
        ∃ (c' : R.flow.RegularChart) (f : c.Carrier → c'.Carrier),
          c.openTimes ∩ Iio (-1 / 2) ⊆ c'.times ∧
          (∀ (b : c.Carrier) (τ : c.times), (τ : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 →
            ∃ h : (τ : ℝ) ∈ c'.times,
              c'.toSpaceTime (f b, ⟨τ, h⟩) =
                pastSliceActionPointGen Ψ v (c.toSpaceTime (b, τ))) ∧
          ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
            riemannianEDistOf (c'.metric τ) (f a) (f b) = riemannianEDistOf (c.metric τ) a b

/-- **Child (S3′-d-Gen): `y∞` is constant along chart worldlines at open times `< -1/2`** (the
`timeConst` field of `IsPastSpacetimeSplittingGen`; Theorem 15.50, `∂_𝔱 y∞ = 0`, TeX 5338), from
the `HasDerivAt … 0` clause of `PastChartIdentitiesGen'`. PROVED: `pastChartTimeConstGen'`.
*`n = 4` counterpart.* `PastChartTimeConstStatement'`
(`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean:158`), PROVED:
`pastChartTimeConst'` (`CentredLimitSpacetimeSplittingPastSplittingActionProof.lean:31`). -/
def PastChartTimeConstStatementGen' : Prop :=
  ∀ (k : ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ yinf : Fin k → R.flow.SpaceTime → ℝ, PastChartIdentitiesGen' R.flow yinf →
    ∀ (c : R.flow.RegularChart) (b : c.Carrier) (τ τ' : c.times),
      (τ : ℝ) ∈ c.openTimes → (τ' : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 → (τ' : ℝ) < -1 / 2 →
      ∀ a, yinf a (c.toSpaceTime (b, τ)) = yinf a (c.toSpaceTime (b, τ'))

/-! ## (S3′-d-Gen), proved -/

/-- **Child (S3′-d-Gen), proved** (port of `pastChartTimeConst'`). Since `R.times = Iic 0`, an
open chart time `σ < -1/2` is an interior chart time, where `PastChartIdentitiesGen'` gives
`HasDerivAt (fun σ => c.chartValue (y∞ a) σ b) 0 σ`; the open times `< -1/2` form an interval,
so the chart value is constant on it. -/
theorem pastChartTimeConstGen' : PastChartTimeConstStatementGen'.{u} := by
  intro k R htimes yinf hids c b τ τ' hτ hτ' hτl hτ'l a
  set J : Set ℝ := c.openTimes ∩ Iio (-1 / 2) with hJdef
  have hJ : J.OrdConnected := c.ordConnected_openTimes.inter ordConnected_Iio
  set g : ℝ → ℝ := fun σ => c.chartValue (yinf a) σ b with hg
  have hderiv : ∀ σ ∈ J, HasDerivAt g 0 σ := by
    rintro σ ⟨hσ, hσl⟩
    have hn : 𝓝[R.times] σ = 𝓝 σ := by
      rw [htimes]
      exact nhdsWithin_eq_nhds.2 (Iic_mem_nhds (by linarith [mem_Iio.1 hσl]))
    have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 (hn ▸ hσ.2)
    exact hids.2.1 c σ hint hσl b a
  have hconst : ∀ x ∈ J, ∀ y ∈ J, x ≤ y → g y = g x := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ J := hJ.out hx hy
    refine constant_of_has_deriv_right_zero (f := g) (a := x) (b := y) ?_ ?_ y
      (right_mem_Icc.2 hxy)
    · exact fun z hz => (hderiv z (hsub hz)).continuousAt.continuousWithinAt
    · exact fun z hz => (hderiv z (hsub (Ico_subset_Icc_self hz))).hasDerivWithinAt
  have hgτ : g τ = yinf a (c.toSpaceTime (b, τ)) := c.chartValue_of_mem (yinf a) τ.2 b
  have hgτ' : g τ' = yinf a (c.toSpaceTime (b, τ')) := c.chartValue_of_mem (yinf a) τ'.2 b
  rw [← hgτ, ← hgτ']
  rcases le_total (τ : ℝ) τ' with h | h
  · exact (hconst _ ⟨hτ, hτl⟩ _ ⟨hτ', hτ'l⟩ h).symm
  · exact hconst _ ⟨hτ', hτ'l⟩ _ ⟨hτ, hτl⟩ h

/-! ## The closers -/

/-- **(S3′-Gen) over its four children** (port of `pastSplittingAction'_of_children`,
`Fin 2 ↦ Fin k`): the slice action of (S3′-a-Gen), with joint continuity (S3′-b-Gen), the chart
field (S3′-c-Gen) and time constancy (S3′-d-Gen); `continuousOn_coord` and `identities` are
hypotheses of (S3′-Gen). -/
theorem pastSplittingActionGen'_of_children (hA : PastSliceActionCoreStatementGen'.{u})
    (hB : PastSliceActionContinuityStatementGen'.{u})
    (hC : PastSliceActionChartStatementGen'.{u})
    (hD : PastChartTimeConstStatementGen'.{u}) : PastSplittingActionStatementGen'.{u} := by
  intro k R H hconc htimes yinf hids hcont hlines
  obtain ⟨Ψ, hΨ⟩ := hA k R hconc htimes yinf hids hcont hlines
  exact ⟨Ψ,
    { regular := hΨ.regular
      zero := hΨ.zero
      add := hΨ.add
      continuousOn := hB k R hconc htimes yinf hids hcont hlines Ψ hΨ
      lipschitz := hΨ.lipschitz
      chart := hC k R hconc htimes yinf hids hcont hlines Ψ hΨ
      shift := hΨ.shift
      timeConst := hD k R htimes yinf hids
      continuousOn_coord := hcont
      identities := hids.toPastChartIdentitiesGen }⟩

/-- **(S3′-Gen) over (S3′-a-Gen), (S3′-b-Gen), (S3′-c-Gen)**, with (S3′-d-Gen) proved
(`pastChartTimeConstGen'`). -/
theorem pastSplittingActionGen'_of_core_continuity_chart
    (hA : PastSliceActionCoreStatementGen'.{u})
    (hB : PastSliceActionContinuityStatementGen'.{u})
    (hC : PastSliceActionChartStatementGen'.{u}) : PastSplittingActionStatementGen'.{u} :=
  pastSplittingActionGen'_of_children hA hB hC pastChartTimeConstGen'

end RicciFlow.Bamler.Structure
