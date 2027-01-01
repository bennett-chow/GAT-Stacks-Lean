/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildrenPrime

/-! # Children of (S3′): the past slice action

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, the spacetime clause line 5343,
`eq_y_infty_identities` lines 5336–5338).

The frozen (S3′) `PastSplittingActionStatement'`
(`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean`) is closed by
`pastSplittingAction'_of_children` over four children with the binders of (S3′):

* (S3′-a) `PastSliceActionCoreStatement'`: a slice action `Ψ` with the fields `regular`, `zero`,
  `add`, `lipschitz`, `shift` of `IsPastSpacetimeSplitting`, and its **chart characterization**
  (`PastSliceActionCore.integralCurve`): in every regular chart `c`, at every open time
  `τ < -1/2`, `s ↦ Ψ_τ(s v, c(b, τ))` is, near `s = 0`, `c(γ(s), τ)` for an integral curve `γ`
  through `b` of `Σₐ vₐ ∇^{g_τ} (y∞ₐ ∘ c_τ)`.
* (S3′-b) `PastSliceActionContinuityStatement'`: every `Ψ` with that characterization is jointly
  continuous on `ℝ² × ℛ_{<-1/2}`.
* (S3′-c) `PastSliceActionChartStatement'`: every such `Ψ` maps regular charts over their open
  times `< -1/2` onto regular charts, isometrically on slices (the `chart` field).
* (S3′-d) `PastChartTimeConstStatement'`: `y∞` is constant along chart worldlines at open times
  `< -1/2` (the `timeConst` field), from the `HasDerivAt … 0` clause of `PastChartIdentities'`.
  Proved in `CentredLimitSpacetimeSplittingPastSplittingActionProof.lean`.

The fields `continuousOn_coord` and `identities` are hypotheses of (S3′)
(`PastChartIdentities'.toPastChartIdentities`).

## Refutation pass (checked by hand)

* (S3′-a) True. At a time `t < -1/2` the slice manifolds `SliceManifold F t n` carry `y∞`
  smooth (slice smoothness of `PastChartIdentities'`, read through the chart slice maps, which
  are Riemannian isometries onto open sets) with orthonormal parallel gradients. The lines of
  `PastSliceLines` are `1`-Lipschitz for `d_t`; as `d_t = d_{g_t}` locally (chart condition (3)),
  their `g_t`-length is at most the parameter length, so they are calibrated lines of the slice
  metric and hence integral curves of `∇y∞_l` (`calibratedLineIntegralCurve`); so the gradients
  are complete. The proved `parallelGradientTranslation` (commuting flows, Lee Thm 9.42) gives
  the action on each slice manifold, extended by the identity off `ℛ_{<-1/2}`. `lipschitz` is
  `d_t ≤ d_{g_t}` (`SliceManifold.edist_toSlice_le_riemannianEDistOf`) with
  `d_{g_t}(x, Φ(x, u)) ≤ |u|`; the characterization is `∂ᵥΦ · v = Σ vₐ ∇y∞ₐ` transported to the
  chart. Junk: `gradientFun` and `hessTensorAt` are read only where `y∞` is smooth.
* (S3′-b) True. The characterization with the action law makes `s ↦ Ψ(s v, x)` the integral
  curve of `Σ vₐ ∇y∞ₐ` on the slice manifold, so it determines `Ψ` on `ℛ_{<-1/2}`. In a chart
  `∇^{g_τ} y∞ₐ` does not depend on `τ` (`∂_τ y∞ = 0` from the `HasDerivAt` clause, and
  `∂_τ (g_τ(∇y, ·)) = -2 Ric(∇y, ·) = 0` since `∇y` is parallel), and chart transitions are time
  independent (`IsHConcentrated.transitionsTimeIndependent`), so on a compact piece of an orbit
  the flow is, for nearby times, the same flow in product charts: joint continuity.
* (S3′-c) True by the same time independence: `S = Ψ_v(c_{τ₀}(M'))` is open in the slice
  manifold at a time `τ₀` of `J = c.openTimes ∩ (-∞, -1/2)`, its points survive to every time of
  `J`, and the flow-box chart `RegularChart.flowBox` over `S` and `J` with `f = Ψ_v ∘ c_{τ₀}`
  satisfies the field; `f` pulls the flow-box metric back to `g_τ` and is a diffeomorphism onto
  `S`, so it preserves the length distances. If `J` or the carrier is empty, `c' = c`, `f = id`.
* (S3′-d) True and proved: `J` is open (`R.times = Iic 0`, so open times `< 0` are interior
  times), and `HasDerivAt … 0` on the interval between two times of `J` forces a constant. The
  Cantor toy of `Checks/ClaudeC/PastSplittingActionJunkDerivRefute001.lean` is excluded since
  the clause is `HasDerivAt`, not `deriv`.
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

/-- **The slice field `Σₐ vₐ ∇^{g_τ}(y∞ₐ ∘ c_τ)`** of `y∞` on the carrier of a regular chart at a
chart time `τ`. -/
def pastChartSliceField (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ)
    (c : F.RegularChart) {τ : ℝ} (hτ : τ ∈ c.times) (v : EuclideanSpace ℝ (Fin 2))
    (p : c.Carrier) : TangentSpace (𝓡 c.dim) p :=
  ∑ a, v a • gradientFun (c.metric τ) (fun q => yinf a (c.toSpaceTime (q, ⟨τ, hτ⟩))) p

/-- **The slice action of (S3′), without the spacetime fields**: the fields `regular`, `zero`,
`add`, `lipschitz`, `shift` of `IsPastSpacetimeSplitting`, and the chart characterization: in a
regular chart `c` at an open time `τ < -1/2`, near `s = 0`, `Ψ_τ(s v, c(b, τ)) = c(γ(s), τ)` for
an integral curve `γ` through `b` of `pastChartSliceField`. -/
structure PastSliceActionCore (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ)
    (Ψ : ∀ t : I, EuclideanSpace ℝ (Fin 2) → F.Slice t → F.Slice t) : Prop where
  /-- `ℛ_{<-1/2}` is invariant under the action. -/
  regular : ∀ x ∈ pastRegularPart F, ∀ v, pastSliceActionPoint Ψ v x ∈ F.regularPart
  /-- The action law at `0`. -/
  zero : ∀ x ∈ pastRegularPart F, Ψ x.time 0 x.point = x.point
  /-- The action law. -/
  add : ∀ x ∈ pastRegularPart F, ∀ v w,
    Ψ x.time (v + w) x.point = Ψ x.time v (Ψ x.time w x.point)
  /-- Unit speed: `d_t(Ψ_v x, Ψ_w x) ≤ |v - w|`. -/
  lipschitz : ∀ x ∈ pastRegularPart F, LipschitzWith 1 fun v => Ψ x.time v x.point
  /-- `y∞ ∘ Ψ_v = y∞ + v`. -/
  shift : ∀ x ∈ pastRegularPart F, ∀ v (a : Fin 2),
    yinf a (pastSliceActionPoint Ψ v x) = yinf a x + v a
  /-- The chart characterization: the orbits are integral curves of `Σₐ vₐ ∇y∞ₐ`. -/
  integralCurve : ∀ (c : F.RegularChart) (τ : ℝ) (hτ : τ ∈ c.openTimes), τ < -1 / 2 →
    ∀ (b : c.Carrier) (v : EuclideanSpace ℝ (Fin 2)), ∃ γ : ℝ → c.Carrier, γ 0 = b ∧
      IsMIntegralCurveAt γ (pastChartSliceField F yinf c hτ.1 v) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), pastSliceActionPoint Ψ (s • v) (c.toSpaceTime (b, ⟨τ, hτ.1⟩)) =
        c.toSpaceTime (γ s, ⟨τ, hτ.1⟩)

end Vocabulary

/-- **Child (S3′-a): the slice action of complete parallel gradients** (Bamler III Theorem 15.50,
line 5343; `parallelGradientTranslation` slice-wise). With the binders of (S3′), there is a
slice action `Ψ` with `PastSliceActionCore`. See the module docstring for the route. -/
def PastSliceActionCoreStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∃ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ

/-- **Child (S3′-b): the slice action is jointly continuous on `ℝ² × ℛ_{<-1/2}`** (natural
topology). With the binders of (S3′), every `Ψ` with `PastSliceActionCore` has the
`continuousOn` field of `IsPastSpacetimeSplitting`. -/
def PastSliceActionContinuityStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × R.flow.SpaceTime =>
        pastSliceActionPoint Ψ q.1 q.2) (univ ×ˢ pastRegularPart R.flow)

/-- **Child (S3′-c): the slice action maps regular charts onto regular charts** (the `chart`
field of `IsPastSpacetimeSplitting`). With the binders of (S3′), every `Ψ` with
`PastSliceActionCore` maps each regular chart, over its open times `< -1/2`, onto a regular chart
through a map of the carriers that is an isometry of every chart slice. -/
def PastSliceActionChartStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∀ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      PastSliceActionCore R.flow yinf Ψ →
      ∀ (c : R.flow.RegularChart) (v : EuclideanSpace ℝ (Fin 2)),
        ∃ (c' : R.flow.RegularChart) (f : c.Carrier → c'.Carrier),
          c.openTimes ∩ Iio (-1 / 2) ⊆ c'.times ∧
          (∀ (b : c.Carrier) (τ : c.times), (τ : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 →
            ∃ h : (τ : ℝ) ∈ c'.times,
              c'.toSpaceTime (f b, ⟨τ, h⟩) = pastSliceActionPoint Ψ v (c.toSpaceTime (b, τ))) ∧
          ∀ τ ∈ c.openTimes, τ < -1 / 2 → ∀ a b : c.Carrier,
            riemannianEDistOf (c'.metric τ) (f a) (f b) = riemannianEDistOf (c.metric τ) a b

/-- **Child (S3′-d): `y∞` is constant along chart worldlines at open times `< -1/2`** (the
`timeConst` field of `IsPastSpacetimeSplitting`), from the `HasDerivAt … 0` clause of
`PastChartIdentities'`. Proved: `pastChartTimeConst'`. -/
def PastChartTimeConstStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))), R.times = Iic 0 →
    ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ, PastChartIdentities' R.flow yinf →
    ∀ (c : R.flow.RegularChart) (b : c.Carrier) (τ τ' : c.times),
      (τ : ℝ) ∈ c.openTimes → (τ' : ℝ) ∈ c.openTimes → (τ : ℝ) < -1 / 2 → (τ' : ℝ) < -1 / 2 →
      ∀ a, yinf a (c.toSpaceTime (b, τ)) = yinf a (c.toSpaceTime (b, τ'))

/-- **(S3′) over its four children**: the slice action of (S3′-a), with joint continuity
(S3′-b), the chart field (S3′-c) and time constancy (S3′-d); `continuousOn_coord` and
`identities` are hypotheses of (S3′). -/
theorem pastSplittingAction'_of_children (hA : PastSliceActionCoreStatement'.{u})
    (hB : PastSliceActionContinuityStatement'.{u}) (hC : PastSliceActionChartStatement'.{u})
    (hD : PastChartTimeConstStatement'.{u}) : PastSplittingActionStatement'.{u} := by
  intro R H hconc htimes yinf hids hcont hlines
  obtain ⟨Ψ, hΨ⟩ := hA R hconc htimes yinf hids hcont hlines
  exact ⟨Ψ,
    { regular := hΨ.regular
      zero := hΨ.zero
      add := hΨ.add
      continuousOn := hB R hconc htimes yinf hids hcont hlines Ψ hΨ
      lipschitz := hΨ.lipschitz
      chart := hC R hconc htimes yinf hids hcont hlines Ψ hΨ
      shift := hΨ.shift
      timeConst := hD R htimes yinf hids
      continuousOn_coord := hcont
      identities := hids.toPastChartIdentities }⟩

end RicciFlow.Bamler.Structure
