/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingChildren

/-! # Children of the past spacetime splitting (Bamler III l.7131)

The frozen `CentredLimitSpacetimeSplittingStatement` (`CentredLimitSpacetimeSplittingChildren.lean`)
is closed by `centredLimitSpacetimeSplitting_of_children` over three children and the two
Theorem 15.50 premises bound exactly as in `centredLimitWindowGradientLines'_of_children`:

* (S1) `CentredPastTiedLimitStatement`: the tied spacetime `y∞` on `ℛ_{<-1/2}` with
  `eq_y_infty_identities` and continuity (`Lem_conv_P_star`; Theorem 15.50 (i)–(iii)).
* (S2) `CentredPastTiedLinesStatement`: over `Thm1550CompletenessStatement E 4 2 2` and
  `Thm1550KernelIdentityStatement E 2`, every such tied `y∞` has complete calibrated slice lines
  at every time `< -1/2` (Theorem 15.50 (v) at `Δ = 2`, TeX lines 5390–5434).
* (S3) `PastSplittingActionStatement` (generic): complete parallel orthonormal gradients with
  `∂_𝔱 y∞ = 0` on an `H`-concentrated metric flow over `(-∞, 0]` generate the slice action
  (`IsPastSpacetimeSplitting`).

## Refutation pass

* (S1) True: the past window version of `CentredWindowTiedLimitStatement` (γ1a-A); the rows'
  splitting maps live on `[zᵢ - δᵢ⁻¹, zᵢ + 1]` (`CentredPastRows.smooth`, `.heat`,
  `splittingStart`), `δᵢ → 0`, so every past time is eventually covered. Not vacuous (static
  flat rows, linear `y`). The identities are claimed on every chart slice at times `< -1/2`.
* (S2) True for `y∞` tied at **every** past regular point (ties pin `y∞` to the Theorem 15.50
  limit). The window-only-tie variant is false (`CentredWindowLimitLinesChildren.lean`, module
  docstring), so the tie binder covers all of `ℛ_{<-1/2}`. Not vacuous (flat `ℝ⁴`). It does not
  claim survival in time: lines lie in one slice.
* (S3) True: the lines are the integral curves of `∇y∞_l` (`d_t = d_g` locally); `∇²y∞ = 0`
  gives `[∇y∞_0, ∇y∞_1] = 0` and `Ric(∇y∞_l) = 0`, which with `∂_𝔱 y∞ = 0` gives
  `[∂_𝔱, ∇y∞_l] = 0`; so the time-`v` map of the commuting flows maps each chart over its open
  times `< -1/2` to a chart, isometrically on slices. Risk: the chart condition needs the time
  independence of chart transitions (Bamler II Claim 9.12.1), hence the `H`-concentration
  binder. Toy refutations (non-isometric, non-commuting, non-invariant) of the conclusion shape:
  `Checks/ClaudeC/SpacetimeSplittingToyRefute001.lean`. A first exit time is compatible with
  the conclusion (`toySplit_exitR`), so (S3) does not encode the l.5826 endpoint gap.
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

/-- **Child (S1): the tied spacetime limit on `ℛ_{<-1/2}`** (Bamler III lines 7127–7131,
`Lem_conv_P_star`, Theorem 15.50 (i)–(iii), `eq_y_infty_identities`). For every subsequence `κ₁`
there are `ξ` and `y∞` on the spacetime of `R`, tied along `κ₁ ∘ ξ` at every regular point at
time `< -1/2`, with the identities on every chart slice at times `< -1/2` and continuous on
`ℛ_{<-1/2}`.

*Route.* As (γ1a-A) `CentredWindowTiedLimitStatement`, over a countable exhaustion of
`ℛ_{<-1/2}` instead of the window: slice-wise past splitting, interior parabolic estimates with
the radius floor, a diagonal subsequence; the tie from the glued maps of Theorem 9.31 and local
equicontinuity. Size: 350–450; split (diagonal) / (tie) if needed. -/
def CentredPastTiedLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        (∀ x ∈ pastRegularPart R.flow,
          CentredLimitPointTieAt C (κ₁ ∘ ξ) (x.time : ℝ) (fun a => yinf a x) x) ∧
        PastChartIdentities R.flow yinf ∧
        ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)

/-- **Child (S2): a tied past limit has complete slice lines** (Bamler III Theorem 15.50 (v),
TeX lines 5390–5434, at `Δ = 2` by Proposition 16.1; line 7131). Over the premises (v)
`Thm1550CompletenessStatement E 4 2 2` and (iv) `Thm1550KernelIdentityStatement E 2`, bound
exactly as in `centredLimitWindowGradientLines'_of_children`: if `y∞` on `R` is tied along `κ₁`
at every regular point at time `< -1/2`, satisfies the identities and is continuous there, then
through every regular point at every time `< -1/2` passes a `1`-Lipschitz calibrated line.

*Route.* As (γ1a-B) `CentredWindowTiedLinesStatement`, on `(-∞, -1/2)`: change of basepoint to
the base rows (Bamler II Theorem 6.40), the Theorem 15.50 instance on the shifted limit with the
two premises and `canonicalSplittingRegularity_two_proved`, then transport and identification
by the ties. Size: 400–600; split (a) change of basepoint, (b) the Theorem 15.50 instance,
(c) transport and identification, as planned for (γ1a-B). -/
def CentredPastTiedLinesStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E 4 2 2 →
  Thm1550KernelIdentityStatement.{u} E 2 → Module.finrank ℝ E = 4 →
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
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAt C κ₁ (x.time : ℝ) (fun a => yinf a x) x) →
      PastChartIdentities R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
      PastSliceLines R.flow yinf

/-- **Child (S3, generic): complete parallel gradients generate the past slice action**
(Bamler III Theorem 15.50, line 5343: "`ℛ` isometrically splits off an `ℝ^k`-factor as a Ricci
flow spacetime"; `ParallelGradientTranslationProof.lean` slice-wise). On an `H`-concentrated
metric flow over `(-∞, 0]`, a continuous `y∞` on `ℛ_{<-1/2}` with the identities and complete
calibrated slice lines admits a slice action `Ψ` with `IsPastSpacetimeSplitting F y∞ Ψ`.

*Route.* (i) Slice lines are integral curves of `∇y∞_l` (`CalibratedLineIntegralCurveStatement`).
(ii) `Ψ_t(v, x)` is the time-`1` map of `Σ vₗ ∇y∞_l` (commuting flows, as in
`parallelGradientTranslation`), defined on all of `ℛ_t` by (i); action law, `y∞`-shift and the
`1`-Lipschitz bound as there. (iii) `Ric(∇y∞_l) = 0` and `∂_𝔱 y∞ = 0` make `∇y∞_l`
time-independent in each chart, so `Ψ_v ∘ c` is a regular chart over the open times `< -1/2`
(isometric slices, heat conditions by composition with chart isometries). (iv) `timeConst` from
`∂_𝔱 y∞ = 0` and continuity. Size: over 400; split (i)–(ii) slice action / (iii) chart. -/
def PastSplittingActionStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∃ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      IsPastSpacetimeSplitting R.flow yinf Ψ

/-- **The past spacetime splitting over (S1), (S2), (S3)** and the Theorem 15.50 premises
(iv), (v). The Proposition 16.1 binder is not used: at `Δ = 2` it enters through (v). -/
theorem centredLimitSpacetimeSplitting_of_children
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hKer : Thm1550KernelIdentityStatement.{u} E 2)
    (h1 : CentredPastTiedLimitStatement.{u} E) (h2 : CentredPastTiedLinesStatement.{u} E)
    (h3 : PastSplittingActionStatement.{u}) :
    CentredLimitSpacetimeSplittingStatement.{u} E := by
  intro _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξ, hξ, yinf, htie, hids, hcont⟩ :=
    h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  have hl := h2 hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ₁ ∘ ξ)
    (hκ₁.comp hξ) yinf htie hids hcont
  obtain ⟨Ψ, hΨ⟩ := h3 R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hlim.2.1 yinf hids hcont hl
  exact ⟨ξ, hξ, yinf, Ψ, htie, hΨ⟩

end RicciFlow.Bamler.Structure
