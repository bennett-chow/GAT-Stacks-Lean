/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitParallelLinesChildren

/-! # Children of (γ1a), Theorem 15.50 at the window on the forward limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (TeX line 5331, (i)–(v)),
`Lem_conv_P_star`, and the proof of `Lem_improve_rrm_10`, lines 7123–7131; Bamler II Theorem
6.40 (change of basepoint). The frozen (γ1a) `CentredWindowLimitLinesStatement`
(`CentredLimitParallelLinesChildren.lean`) is closed by `centredWindowLimitLines_of_children` over:

* (γ1a-A) `CentredWindowTiedLimitStatement`: a tied `y∞` on `R`, tied at **every** regular point
  of every window slice, with the window chart identities. No Theorem 15.50 (iv)/(v) premise.
* (γ1a-B) `CentredWindowTiedLinesStatement`: every such tied `y∞` has the window slice lines
  (over the premises `Thm1550CompletenessStatement E 4 2 2`, `Thm1550KernelIdentityStatement E 2`).

## Refutation pass

A first attempt split the conclusion as (tie at `-5/8` and identities) / (lines for any `y∞` with
these). That second child is **false**: a tie at the slice `-5/8` and `∂_t y∞ = 0` pin `y∞` only
along worldlines through regular points of that slice, while lines are claimed through every
regular point of every window slice; changing `y∞` at points born after `-5/8` breaks
calibration without touching the hypotheses. So (γ1a-A) ties `y∞` at every window slice, which
pins it on the whole window regular part, and (γ1a-B) may then identify it with the Theorem 15.50
limit. Second risk, recorded on (γ1a-B): the base change K1 in the repository
(`CentredBaseChangeFlowIsometryStatement`) needs a regular Claim centre `c₀(q₀, -1/2)`, which
(γ1a) does not have; (γ1a-B)'s route needs the change of basepoint for the limit conjugate heat
flow of `ν_{pᵢ,zᵢ}` (Theorem 6.40 does not need a regular centre).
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

/-! ## Vocabulary: the two halves of `WindowLineData` -/

/-- The window chart identities (the first two clauses of `WindowLineData`). -/
def WindowChartIdentities {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) :
    Prop :=
  (∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
    (∀ (j l : Fin 2) (p : c.Carrier), (c.metric s).inner p
      (gradientFun (c.metric s) (fun q => yinf j (c.toSpaceTime (q, ⟨s, hs⟩))) p)
      (gradientFun (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p) =
        if j = l then 1 else 0) ∧
    ∀ (l : Fin 2) (p : c.Carrier),
      hessTensorAt (c.metric s) (fun q => yinf l (c.toSpaceTime (q, ⟨s, hs⟩))) p = 0) ∧
  (∀ (c : F.RegularChart) (s : ℝ), s ∈ interior c.times → s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
    ∀ (p : c.Carrier) (l : Fin 2), deriv (fun σ => c.chartValue (yinf l) σ p) s = 0)

/-- The window slice lines (the last clause of `WindowLineData`). -/
def WindowSliceLines {I : Set ℝ} (F : MetricFlow.{u} I) (yinf : Fin 2 → F.SpaceTime → ℝ) :
    Prop :=
  ∀ t : I, (t : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) → ∀ x : F.Slice t,
    (⟨t, x⟩ : F.SpaceTime) ∈ F.regularPart → ∀ l : Fin 2,
      ∃ γ : ℝ → F.Slice t, γ 0 = x ∧ (∀ σ, (⟨t, γ σ⟩ : F.SpaceTime) ∈ F.regularPart) ∧
        LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, x⟩ + σ

/-! ## The children -/

/-- **Child (γ1a-A): the tied space-time limit on the window** (Bamler III lines 7123–7131,
`Lem_conv_P_star`, `eq_y_infty_identities`). For every subsequence `κ₁` there are `ξ` and `y∞` on
the space-time of `R`, tied along `κ₁ ∘ ξ` at every regular point of every window slice
`s ∈ (-3/4, -1/2)` (`CentredLimitPointTieAt`), with the window chart identities.

*Route.* At each slice `s < -1/2` Lane A's `CentredLimitPastSplittingStatement'` (proved over the
kernel floor) gives coordinate limits with orthonormal parallel gradients on every chart slice;
the space-time `C^∞_loc` limit of the normalized coordinates on the window charts (the route of
`CentredLimitTieSpaceTimeStatement`, interior parabolic estimates with the radius floor) with a
diagonal over a countable exhaustion of `ℛ_{(-3/4,-1/2)}` gives one `ξ` and a jointly smooth
`y∞`; `∂_t y∞ = Δ y∞ = tr ∇²y∞ = 0`. The tie at a regular point: the glued maps of Theorem 9.31
are tied to `C`, and the coordinates are locally equicontinuous, so every within-`C` sequence
gives the same limit. Size: 350–450 (the diagonal and the tie; the slice identities are reused).

*Refute verdict.* True; every claim is at window times `< -1/2`, inside the past splitting
region. Not vacuous (static flat rows, linear `y`). The tie is at every regular point at time `s`
(including points not on worldlines through the slice `-5/8`), which the local smooth convergence
on all of `ℛ_{(-3/4,-1/2)}` gives. Quantifiers: `ξ`, `y∞` after `κ₁`. -/
def CentredWindowTiedLimitStatement (E : Type uE) [NormedAddCommGroup E]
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
        (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart →
          (x.time : ℝ) = s → CentredLimitPointTieAt C (κ₁ ∘ ξ) s (fun a => yinf a x) x) ∧
        WindowChartIdentities R.flow yinf

/-- **Child (γ1a-B): a tied window limit has complete slice lines** (Bamler III Theorem 15.50 (v),
TeX lines 5391–5430, at `Δ = 2`; line 7131). Over the premises (iv), (v): if `y∞` on `R` is tied
along `κ₁` at every regular point of every window slice and has the window chart identities, then
through every regular point of every window slice passes a `1`-Lipschitz calibrated line.

*Route.* Change of basepoint (Bamler II Theorem 6.40): along a subsequence, `ν_{pᵢ,zᵢ}` converge
within `C` to a conjugate heat flow `μ` on `R_{< -1/2}`, and the base rows `h.baseRow` converge to
`R'` with `R'_{< 0} ≅ (R_{< -1/2}, μ)` shifted by `+1/2`, compatibly with the correspondences.
The base rows carry the strong splitting `h.split` at their pole, so Theorem 15.50 applies on a
window `(a, 0)`, `a < -1/4`: the compactness child gives `y∞'`, the proved Gram/Hessian/time
children (i)–(iii), the premise `Thm1550KernelIdentityStatement` (iv), with kernel-tied glued maps
(`LimitRowSpacetimeMaps'`), and the premise `Thm1550CompletenessStatement` (v) at
`Δ = 2` (`canonicalSplittingRegularity_two_proved`). `y∞'` transported to `R` is tied along a
subsequence of `κ₁`, so it equals `y∞` at every window regular point (ties pin values), and its
lines (`Thm1550Complete`, transported by the slice isometries) are the claimed lines. Size:
400–600; planned split: (a) change of basepoint without a regular centre (K1's generalization,
with correspondence compatibility), (b) the Theorem 15.50 instance on `R'`, (c) transport and the
identification by the ties.

*Refute verdict.* True; the hypothesis ties `y∞` on the whole window regular part, so it is the
Theorem 15.50 limit there (see the module docstring for the false variant tied at `-5/8` only).
Not vacuous (static flat rows). Risk: K1 as frozen needs a regular centre; the route needs (a). -/
def CentredWindowTiedLinesStatement (E : Type uE) [NormedAddCommGroup E]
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
      (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart →
        (x.time : ℝ) = s → CentredLimitPointTieAt C κ₁ s (fun a => yinf a x) x) →
      WindowChartIdentities R.flow yinf → WindowSliceLines R.flow yinf

/-! ## The assembly -/

/-- **(γ1a) over (γ1a-A) and (γ1a-B).** The tie at `-5/8` is the window tie at `s = -5/8`. -/
theorem centredWindowLimitLines_of_children
    (hA : CentredWindowTiedLimitStatement.{u} E)
    (hB : CentredWindowTiedLinesStatement.{u} E) :
    CentredWindowLimitLinesStatement.{u} E := by
  intro _ hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξ, hξ, yinf, htie, hids⟩ := hA hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  have hl := hB hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim (κ₁ ∘ ξ)
    (hκ₁.comp hξ) yinf htie hids
  exact ⟨ξ, hξ, yinf, fun x => htie (-5 / 8) ⟨by norm_num, by norm_num⟩ _
    (x : R.flow.regularPart).2 x.2.1, hids.1, hids.2, hl⟩

end RicciFlow.Bamler.Structure
