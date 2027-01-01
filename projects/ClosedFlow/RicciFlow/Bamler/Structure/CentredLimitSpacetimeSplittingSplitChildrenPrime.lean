/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildren

/-! # The past spacetime splitting over (S1′), (S2), (S3′)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131; Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331, `eq_y_infty_identities` lines 5336–5338).

The frozen (S3) `PastSplittingActionStatement` (`CentredLimitSpacetimeSplittingSplitChildren.lean`)
is **false as stated** (`Checks/ClaudeC/PastSplittingActionJunkDerivRefute001.lean`): its time
clause `deriv (fun σ => c.chartValue (yinf l) σ p) s = 0` is satisfied by junk at points of
non-differentiability, so `yinf + g(𝔱) e₀` with a Cantor-type `g` (continuous, non-constant,
`deriv g ≡ 0`) keeps every hypothesis and breaks the `timeConst` field.

This file (coordinator ruling, add-only) replaces the time clause by `HasDerivAt … 0 s`:

* `PastChartIdentities'`: `PastChartIdentities` with the time clause
  `HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s` and slice smoothness of `y∞`;
  `PastChartIdentities'.toPastChartIdentities` recovers the frozen version (`HasDerivAt.deriv`).
* (S1′) `CentredPastTiedLimitStatement'`: (S1) with `PastChartIdentities'`.
* (S2′) `CentredPastTiedLinesStatement'`: (S2) with the eventual tie and `PastChartIdentities'`.
* (S3′) `PastSplittingActionStatement'`: (S3) with `PastChartIdentities'` in the hypotheses.
* `centredLimitSpacetimeSplitting_of_children'`: the **unchanged** frozen
  `CentredLimitSpacetimeSplittingStatement` over (S1′), (S2′), (S3′) and the Theorem 15.50
  premises (iv), (v). The parent's full-sequence tie comes from the eventual tie by
  `CentredLimitPointTieAt.of_tail`.

## The eventual tie (Lane A's refutation of (S2))

`CentredLimitPointTieAt C κ s v x` quantifies over row points `xs n` at slice time `s` for
**every** `n`; row `n` lives on `[shiftStart, 0]`, `shiftStart = -(1/2 + δ⁻¹)`
(`CentredPastRows.limitRow_shiftStart`). Below `S₀ = maxₙ shiftStart` there are no such
sequences, so the tie is vacuous there and does not pin `y∞`
(`Checks/ClaudeC/PastTieVacuousToyRefute001.lean`). (S1′) and (S2′) therefore state the tie
**eventually**: for some `M`, every row of the tail `κ ∘ (· + M)` lives at `x.time`, and the tie
holds along that tail. A tail tie implies the full tie (`CentredLimitPointTieAt.of_tail`:
restrict a convergent full sequence to the tail, `tendsto_add_atTop_iff_nat`), which is what
the frozen parent asks for.

## Refutation pass (checked by hand)

* (S1′) True: `y∞` is the local smooth limit of the splitting maps on `ℛ` (Theorem 15.50 (i)),
  so `(σ, p) ↦ y∞(c(p, σ))` is smooth at interior chart times and `∂_σ` of it is the limit of
  `∂_𝔱 yᵢ → 0` (`eq_y_infty_identities`); hence `HasDerivAt … 0 s`. The Cantor toy is excluded
  (a smooth limit has no singular part). Not vacuous (static flat rows, linear `y`).
* (S3′) The Cantor toy is excluded: `HasDerivAt … 0` at every interior chart time `< -1/2`
  makes `σ ↦ y∞(c(p, σ))` constant on each interval of such times (`timeConst`). The other
  toys of `Checks/ClaudeC/SpacetimeSplitChildrenToyRefute001.lean` and
  `SpacetimeSplittingToyRefute001.lean` are unchanged. A remaining junk point, recorded for the
  split of (S3′) (`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`): the slice
  clauses use `gradientFun` and `hessTensorAt`, which are junk at non-differentiable points;
  smoothness of `y∞` on slices is then a regularity theorem (everywhere differentiable
  solutions of `|∇y| = 1` are `C^{1,1}`, and `∇²y = 0` a.e. bootstraps to `C^∞`), true but not
  in the library. (S1′) therefore supplies it directly: `PastChartIdentities'` carries
  slice smoothness (`ContMDiff`) of `y∞` at times `< -1/2`, true since `y∞` is the smooth
  local limit on `ℛ`.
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

section Vocabulary

variable {I : Set ℝ}

/-- **The identities `eq_y_infty_identities` at times `< -1/2`, with a genuine time
derivative** (Theorem 15.50): as `PastChartIdentities`, but the time clause is
`HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s` at interior chart times `< -1/2`, and
`y∞` is smooth on each chart slice at times `< -1/2` (so the slice clauses' `gradientFun` and
`hessTensorAt` are not junk; `y∞` is a smooth local limit on `ℛ`, Theorem 15.50 (i)). -/
def PastChartIdentities' (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) : Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 →
    (∀ (j l : Fin 2) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin 2) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s < -1 / 2 →
    ∀ (p : c.Carrier) (l : Fin 2), HasDerivAt (fun σ => c.chartValue (yinf l) σ p) 0 s) ∧
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s < -1 / 2 → ∀ l : Fin 2,
    ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))))

/-- The genuine time derivative gives the frozen (junk-tolerant) identities. -/
theorem PastChartIdentities'.toPastChartIdentities {F : MetricFlow.{u} I}
    {yinf : Fin 2 → F.SpaceTime → ℝ} (h : PastChartIdentities' F yinf) :
    PastChartIdentities F yinf :=
  ⟨h.1, fun c s hs hs' p l => (h.2.1 c s hs hs' p l).deriv⟩

end Vocabulary

section Tie

variable [NeZero (Module.finrank ℝ E)] {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
  {h : CentredPastRows A X e y w T₀ L z p B δ D} {Y : ℝ} {hent : h.PoleEntropy Y}
  {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u}
    (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}

/-- **A tail tie is a full tie**: if `v` is tied at `x` along the tail `κ ∘ (· + M)`, it is
tied along `κ`. A sequence converging along `κ` converges along the tail, and the limit of the
coordinates along the tail is their limit along `κ`. -/
theorem CentredLimitPointTieAt.of_tail {κ : ℕ → ℕ} {M : ℕ} {s : ℝ} {v : Fin 2 → ℝ}
    {x : R.flow.SpaceTime} (hv : CentredLimitPointTieAt C (κ ∘ (· + M)) s v x) :
    CentredLimitPointTieAt C κ s v x := by
  intro xs hxs a
  have hM : StrictMono (· + M : ℕ → ℕ) := fun _ _ hmn => Nat.add_lt_add_right hmn M
  have hxs' : CentredLimitPointsConverge C (κ ∘ (· + M)) (fun _ => s)
      (fun k => xs (k + M)) x := by
    obtain ⟨xs₀, hxs₀, hc⟩ := hxs
    exact ⟨fun k => xs₀ (k + M), fun k => hxs₀ (k + M),
      MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hM hc⟩
  exact (tendsto_add_atTop_iff_nat M).1 (hv (fun k => xs (k + M)) hxs' a)

end Tie

/-- **Child (S1′): the tied spacetime limit on `ℛ_{<-1/2}`, with a genuine time derivative.**
(S1) `CentredPastTiedLimitStatement` with `PastChartIdentities'` in place of
`PastChartIdentities` and the eventual tie (module docstring) in place of the full tie
(Bamler III lines 7127–7131, Theorem 15.50 (i)–(iii)). Owner: Lane A.

*Truth.* `y∞` is the smooth local limit on `ℛ`, so its chart representation is smooth at
interior chart times with vanishing `∂_σ` (module docstring). -/
def CentredPastTiedLimitStatement' (E : Type uE) [NormedAddCommGroup E]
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
        (∀ x ∈ pastRegularPart R.flow, ∃ M : ℕ,
          (∀ n, (h.limitRow Y hent (φ ((κ₁ ∘ ξ) (n + M)))).shiftStart ≤ (x.time : ℝ)) ∧
          CentredLimitPointTieAt C ((κ₁ ∘ ξ) ∘ (· + M)) (x.time : ℝ) (fun a => yinf a x) x) ∧
        PastChartIdentities' R.flow yinf ∧
        ∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)

/-- **Child (S2′): a tied past limit has complete slice lines.** (S2)
`CentredPastTiedLinesStatement` with the eventual tie of (S1′) and `PastChartIdentities'` in the
hypotheses (Bamler III Theorem 15.50 (v), TeX lines 5390–5434, at `Δ = 2`; line 7131). Owner:
Lane A.

*Truth.* As (S2): the ties identify `y∞` with the Theorem 15.50 limit; that identification
is a statement about limits, so a tie along a tail of `κ₁` suffices, and the eventual tie is
not vacuous below `maxₙ shiftStart`. -/
def CentredPastTiedLinesStatement' (E : Type uE) [NormedAddCommGroup E]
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
      (∀ x ∈ pastRegularPart R.flow, ∃ M : ℕ,
        (∀ n, (h.limitRow Y hent (φ (κ₁ (n + M)))).shiftStart ≤ (x.time : ℝ)) ∧
        CentredLimitPointTieAt C (κ₁ ∘ (· + M)) (x.time : ℝ) (fun a => yinf a x) x) →
      PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
      PastSliceLines R.flow yinf

/-- **Child (S3′, generic): complete parallel gradients generate the past slice action.**
(S3) `PastSplittingActionStatement` with `PastChartIdentities'` in the hypotheses (Bamler III
Theorem 15.50, line 5343). Owner: Lane C; split in
`CentredLimitSpacetimeSplittingPastSplittingActionChildren.lean`. -/
def PastSplittingActionStatement' : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {H : ℝ≥0}, R.flow.IsHConcentrated H →
    R.times = Iic 0 → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    PastChartIdentities' R.flow yinf → (∀ a, ContinuousOn (yinf a) (pastRegularPart R.flow)) →
    PastSliceLines R.flow yinf →
    ∃ Ψ : ∀ t, EuclideanSpace ℝ (Fin 2) → R.flow.Slice t → R.flow.Slice t,
      IsPastSpacetimeSplitting R.flow yinf Ψ

/-- **The past spacetime splitting over (S1′), (S2′), (S3′)** and the Theorem 15.50 premises
(iv), (v), for the unchanged frozen `CentredLimitSpacetimeSplittingStatement`. The full tie of
the parent comes from the eventual tie of (S1′) by `CentredLimitPointTieAt.of_tail`. -/
theorem centredLimitSpacetimeSplitting_of_children'
    (hComp : Thm1550CompletenessStatement.{u} E 4 2 2)
    (hKer : Thm1550KernelIdentityStatement.{u} E 2)
    (h1 : CentredPastTiedLimitStatement'.{u} E) (h2 : CentredPastTiedLinesStatement'.{u} E)
    (h3 : PastSplittingActionStatement'.{u}) :
    CentredLimitSpacetimeSplittingStatement.{u} E := by
  intro _ _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξ, hξ, yinf, htie, hids, hcont⟩ :=
    h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  have hl := h2 hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ₁ ∘ ξ)
    (hκ₁.comp hξ) yinf htie hids hcont
  obtain ⟨Ψ, hΨ⟩ :=
    h3 R (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hlim.2.1 yinf hids hcont hl
  refine ⟨ξ, hξ, yinf, Ψ, fun x hx => ?_, hΨ⟩
  obtain ⟨M, -, hM⟩ := htie x hx
  exact hM.of_tail

end RicciFlow.Bamler.Structure
