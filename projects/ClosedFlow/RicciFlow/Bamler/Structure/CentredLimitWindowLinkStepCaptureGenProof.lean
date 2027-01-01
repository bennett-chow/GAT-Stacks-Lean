/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberConstancyGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowCylinderFloorCaptureProof
import RicciFlow.Bamler.Structure.CentredLimitSmoothNbhdProof
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # (17-Gen) the link step capture, over two limit-row children

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202; Claim 9.24.1,
l.6232–6275) and Theorem 9.31(c); used for Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
lines 7127–7131. Target: `CentredLimitWindowLinkStepCaptureStatementGen E n`
(`CentredLimitWindowFiberConstancyGenSplit.lean`, job J99), and its `n = 4` counterpart, S1 leaf
17 `CentredLimitWindowLinkStepCaptureStatement`
(`CentredLimitWindowCylinderFloorCaptureProof.lean`).

## The reduction to limit rows (proved)

Both frozen statements mention the rows only through their limit rows (`h.pastLimitRow`,
`h.limitRow`), whose manifold is reducibly `(X i).data.M` and whose metric is the source metric
(`timeRestrict` keeps `base`). The source curvature radius is at most the row radius
(`parabolicBoundRadius_anti_domain_hr`: the row slab lies in the source's regular times), so the
source floor is a row floor. Hence both are instances of the dimension-free
`LimitRowLinkStepCaptureStatement` (any `Z : ℕ → LimitRow E Y` with tolerance `→ 0`):

* `centredLimitWindowLinkStepCaptureGen_of_limitRow` (every `n`);
* `centredLimitWindowLinkStepCapture_of_limitRow` (`n = 4`, S1 leaf 17).

## The limit-row statement over two proof steps (closer proved)

* (17-a) `LimitRowLinkSameTimeCaptureStatement`: the targets at the anchor time (`vₖ = uₖ`).
  Theorem 9.24 at the anchor and the stage capture of `B(aₖ, ρ/32)`.
* (17-b) `LimitRowLinkBackwardShiftStatement`: from the same-time limit `y' ∈ ℛ` and offsets
  `vₖ - uₖ → σ₀ ∈ [-(ρ/32)², 0]` to the shifted targets. Claim 9.24.1(b) at `σ₀`, and 9.31(c).

`limitRowLinkStepCapture_of_children` proves the limit-row statement over (17-a), (17-b): the
offsets lie in the compact `[-(ρ/32)², 0]`, so along a subsequence they converge
(`IsCompact.tendsto_subseq`); then (17-a) and (17-b) along further subsequences.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The dimension-free statement and its two children -/

variable (E) in
/-- **(17-L) the link step capture on limit rows** (Bamler II Theorems 9.24 and 9.31(c); Bamler
III l.7127–7131). For limit rows `Z` with tolerance `→ 0` and a slab limit `C`: anchors
`(aₖ, T + uₖ)`, `uₖ ∈ [-7/8, -1/2]`, converging within `C` along `σ`, with row radius
`r_Rm(aₖ, T + uₖ) ≥ ρ` eventually, `0 < ρ ≤ 1`; targets `bₖ` with `d_{T+uₖ}(aₖ, bₖ) < ρ/32` at
times `vₖ ∈ [uₖ - (ρ/32)², uₖ]`. Then a subsequence of `(bₖ, vₖ)` converges within `C` to a point
of `ℛ`.

*Why true.* The frozen `n = 4` leaf's verdict, with the row radius in place of the source radius
(the weaker floor, and the one `selbr_window_rows_thm924` consumes as `selbrRowRadius`):
`selbr_window_rows_thm924` at scale `ρ/8`, `thm924` at `D = ρ/16`, stage capture of `B(aₖ, ρ/32)`
with backward window `ρ²/512 > (ρ/32)²`, Claim 9.24.1(b) at a limit offset, 9.31(c) for the
varying offsets; the limit lies in `P°(y; ρ/16, …) ⊆ ℛ* ⊆ ℛ`. No dimension enters.
*Paper check.* Bamler II Theorem 9.24 is stated for every `n` (constants depend on `n`, `Y`);
the rows enter only through the limit rows. -/
def LimitRowLinkStepCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (Z (φ (σ k))).M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (σ k))).S (a k)
        ((Z (φ (σ k))).T + uq k)) →
    ∀ (vq : ℕ → ℝ) (b : ∀ k, (Z (φ (σ k))).M),
      (∀ k, vq k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k)) →
      (∀ k, riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf' : R.flow.SpaceTime, yinf' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => vq (μ' k)) (fun k => b (μ' k)) yinf'

variable (E) in
/-- **Child (17-a): same-time capture** (Bamler II, arXiv:2008.09298v2, Theorem 9.24 l.6202 and
the stage capture in the proof of Claim 9.24.1, l.6232–6275; Bamler III l.7127–7131). The binders
of (17-L) with `vₖ = uₖ`: targets `bₖ` within `ρ/32` of the anchors at the anchor times. Then a
subsequence of `(bₖ, uₖ)` converges within `C` to a point of `ℛ`.

*Why true.* `selbr_window_rows_thm924` (its `hrad` is the row floor at the anchor) at scale
`ρ/8` and `thm924` at `D = ρ/16` give `P°(yinf; ρ/16, -(ρ/16)², T*) ⊆ ℛ*` with smooth convergence
there; the stage of `limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` with capture
radius `3ρ/64 > ρ/32` captures `bₖ` as stage points `ψₖ(qₖ)`, `qₖ` in a compact ball of the
limit slice; along a subsequence `qₖ → q` and `(bₖ, uₖ) → χ(0, q) ∈ ℛ* ⊆ ℛ` (Claim 9.24.1(b) at
`σ₀ = 0`, stage continuity `parabolicStageChartEDist`). It is (17-L) at `vq = uq`, so true with
(17-L). -/
def LimitRowLinkSameTimeCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (Z (φ (σ k))).M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (σ k))).S (a k)
        ((Z (φ (σ k))).T + uq k)) →
    ∀ b : ∀ k, (Z (φ (σ k))).M,
      (∀ k, riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y'

variable (E) in
/-- **Child (17-b): backward shift at a limit offset** (Bamler II, arXiv:2008.09298v2, Claim
9.24.1(b) l.6232–6275 and Theorem 9.31(c); Bamler III l.7127–7131). The binders of (17-L), and in
addition: the targets at the anchor times converge within `C` along `σ` to `y' ∈ ℛ`, and the
offsets converge, `vₖ - uₖ → σ₀`. Then a subsequence of `(bₖ, vₖ)` converges within `C` to a point
of `ℛ`.

*Why true.* As in (17-a), `P°(yinf; ρ/16, -(ρ/16)², T*) ⊆ ℛ*` with stage charts `ψₖ` on the
backward window `ρ²/512 > (ρ/32)² ≥ -σ₀`; `bₖ = ψₖ(qₖ, 0)` with `qₖ → q`, `y' = χ(0, q)`. The stage
charts are static in the rows, so `(bₖ, vₖ) = ψₖ(qₖ, vₖ - uₖ)`; Claim 9.24.1(b) at `(σ₀, q)` and
stage continuity give convergence to `χ(σ₀, q) ∈ P°(…) ⊆ ℛ`, the varying offsets handled by
Theorem 9.31(c) (`limitRowGlueLocalTendsto`: the row distance at the limit time `→ 0`). Implied
by (17-L) (drop `y'`, `σ₀`), so true with (17-L). -/
def LimitRowLinkBackwardShiftStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (Z (φ (σ k))).M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime), (∀ k, uq k ∈ Icc (-7 / 8 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ uq a yinf →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (σ k))).S (a k)
        ((Z (φ (σ k))).T + uq k)) →
    ∀ (vq : ℕ → ℝ) (b : ∀ k, (Z (φ (σ k))).M),
      (∀ k, vq k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k)) →
      (∀ k, riemannianEDistOf ((Z (φ (σ k))).S.base.metric ((Z (φ (σ k))).T + uq k))
        (a k) (b k) < ENNReal.ofReal (ρ / 32)) →
    ∀ y' : R.flow.SpaceTime, y' ∈ R.flow.regularPart → CentredLimitPointsConverge C σ uq b y' →
    ∀ σ₀ : ℝ, Tendsto (fun k => vq k - uq k) atTop (𝓝 σ₀) →
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ yinf' : R.flow.SpaceTime, yinf' ∈ R.flow.regularPart ∧
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => vq (μ' k)) (fun k => b (μ' k)) yinf'

/-- **(17-L) over (17-a) and (17-b)** (see the module docstring). -/
theorem limitRowLinkStepCapture_of_children (ha : LimitRowLinkSameTimeCaptureStatement.{u} E)
    (hb : LimitRowLinkBackwardShiftStatement.{u} E) :
    LimitRowLinkStepCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq b hv hd
  have hoff : ∀ k, vq k - uq k ∈ Icc (-(ρ / 32) ^ 2) 0 := fun k =>
    ⟨by linarith [(hv k).1], by linarith [(hv k).2]⟩
  obtain ⟨σ₀, -, μ₁, hμ₁, hσ₀⟩ := (isCompact_Icc).tendsto_subseq hoff
  obtain ⟨μ₂, hμ₂, y', hy', hc'⟩ := ha Y Z htol φ R C hlim (σ ∘ μ₁) (hσ.comp hμ₁)
    (fun k => a (μ₁ k)) (fun k => uq (μ₁ k)) yinf (fun k => hu (μ₁ k)) (hconv.comp hμ₁) ρ hρ hρ1
    (hμ₁.tendsto_atTop.eventually hfl) (fun k => b (μ₁ k)) (fun k => hd (μ₁ k))
  obtain ⟨μ₃, hμ₃, y'', hy'', hc''⟩ := hb Y Z htol φ R C hlim (σ ∘ μ₁ ∘ μ₂)
    (hσ.comp (hμ₁.comp hμ₂)) (fun k => a (μ₁ (μ₂ k))) (fun k => uq (μ₁ (μ₂ k))) yinf
    (fun k => hu (μ₁ (μ₂ k))) (hconv.comp (hμ₁.comp hμ₂)) ρ hρ hρ1
    ((hμ₁.comp hμ₂).tendsto_atTop.eventually hfl) (fun k => vq (μ₁ (μ₂ k)))
    (fun k => b (μ₁ (μ₂ k))) (fun k => hv (μ₁ (μ₂ k))) (fun k => hd (μ₁ (μ₂ k))) y' hy' hc' σ₀
    (hσ₀.comp hμ₂.tendsto_atTop)
  exact ⟨μ₁ ∘ μ₂ ∘ μ₃, hμ₁.comp (hμ₂.comp hμ₃), y'', hy'', hc''⟩

/-! ## The frozen statements are instances -/

section Gen

variable {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)} {A : ℝ}
  {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
  {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
  {δ D : ℕ → ℝ}

/-- The source curvature radius is at most the radius of the limit row (dimension-`n` form of
`CentredPastRows.curvatureRadius_le_limitRow_shift`). -/
theorem CentredSplitRowsGen.curvatureRadius_le_pastLimitRow_shift [NeZero (Module.finrank ℝ E)]
    (h : CentredSplitRowsGen n Φ A X y s p B δ D) (Y : ℝ) (hent : h.PastPoleEntropy Y) (i : ℕ)
    (q : (X i).data.M) (t₀ : ℝ) :
    curvatureRadius (X i).data.S q ((h.pastLimitRow Y hent i).T + t₀) ≤
      curvatureRadius (h.pastLimitRow Y hent i).S q ((h.pastLimitRow Y hent i).T + t₀) := by
  unfold curvatureRadius
  refine parabolicBoundRadius_anti_domain_hr ?_ _ _
  intro t ht
  exact (X i).domain.regular_subset (h.pastSlab i ht)

end Gen

/-- **(17-Gen) from (17-L)**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_limitRow
    (hL : LimitRowLinkStepCaptureStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n := by
  intro _ _ _ _ A X y s p B δ D h Y hent φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq b hv
    hd
  exact hL Y (h.pastLimitRow Y hent) (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim σ hσ
    a uq yinf hu hconv ρ hρ hρ1
    (hfl.mono fun k hk => hk.trans (h.curvatureRadius_le_pastLimitRow_shift Y hent _ _ _))
    vq b hv hd

/-- **S1 leaf 17 (`n = 4`) from (17-L).** -/
theorem centredLimitWindowLinkStepCapture_of_limitRow
    (hL : LimitRowLinkStepCaptureStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq
    b hv hd
  exact hL Y (h.limitRow Y hent) (h.limitRow_tolerance_tendsto Y hent) φ R C hlim σ hσ
    a uq yinf hu hconv ρ hρ hρ1
    (hfl.mono fun k hk => hk.trans (h.curvatureRadius_le_limitRow_shift Y hent _ _ _)) vq b hv hd

/-- **(17-Gen) over (17-a) and (17-b).** -/
theorem centredLimitWindowLinkStepCaptureGen_of_children
    (ha : LimitRowLinkSameTimeCaptureStatement.{u} E)
    (hb : LimitRowLinkBackwardShiftStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_limitRow (limitRowLinkStepCapture_of_children ha hb) n

/-- **S1 leaf 17 (`n = 4`) over (17-a) and (17-b).** -/
theorem centredLimitWindowLinkStepCapture_of_children
    (ha : LimitRowLinkSameTimeCaptureStatement.{u} E)
    (hb : LimitRowLinkBackwardShiftStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_limitRow (limitRowLinkStepCapture_of_children ha hb)

end RicciFlow.Bamler.Structure
