/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLinkBackwardShiftProof

/-! # (17-b-i) backward-shift subconvergence, over one short backward step

Bamler II, arXiv:2008.09298v2, Claim 9.24.1(b) (l.6232–6275) and Theorem 9.31(c); Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target:
`LimitRowLinkBackwardShiftSubconvergeStatement E` (`LimitRowLinkBackwardShiftProof.lean`, J164).

The stage of Theorem 9.24 about a limit point of row points with row radius `≥ ρ₁` reaches back
only `≈ ρ₁² / (32 n²)` in time, shorter than the offset `(ρ/32)²` of (17-b-i) once `n ≥ 3`. So
the offset is covered by a chain of `N` equal backward steps at the same manifold points `bₖ`,
`N` depending only on `n`:

* (17-b-i-S) `LimitRowBackwardShortStepStatement` (open): there is `δ = δ(n) > 0` such that if
  row points `(bₖ, wₖ)` converge within `C` (along `σ`), with eventually `r_Rm(bₖ, T + wₖ) ≥ ρ₁`,
  then for targets `w'ₖ ∈ [wₖ - δ ρ₁², wₖ]` with `w'ₖ - wₖ → s₀` a subsequence of `(bₖ, w'ₖ)`
  converges within `C`.
* the chain (proved here, `limitRowLinkBackwardShiftSubconverge_of_shortStep`): the times
  `w_j = u + j (v - u)/N`, `0 ≤ j ≤ N`, all lie in `[u - (ρ/32)², u]`, so (17-b-ii)
  (`limitRowBackwardShiftRadiusFloor`) gives `r_Rm(bₖ, T + w_j) ≥ c ρ` at every step; with
  `ρ₁ = min c 1 · ρ` and `N ≥ 1/(1024 δ min(c,1)²)` each step has length
  `≤ (ρ/32)²/N ≤ δ ρ₁²`. Induction on `j`, passing to a further subsequence at each step.

Corollaries over (17-b-i-S) alone: (17-b), (17-L) `limitRowLinkStepCapture`, Gen leaf 17 and
`n = 4` leaf 17.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (17-b-i-S): one short backward step at the same manifold points** (Bamler II,
arXiv:2008.09298v2, Theorem 9.24 and Claim 9.24.1(b), l.6232–6275). There is `δ = δ(n) > 0`
such that: let row points `(bₖ, wₖ)` of `φ ∘ σ`, `wₖ ∈ [-15/16, -1/2]`, converge within `C`
along `σ` to `y`, with eventually `r_Rm(bₖ, T + wₖ) ≥ ρ₁`, `0 < ρ₁ ≤ 1`; let
`w'ₖ ∈ [wₖ - δ ρ₁², wₖ]` with `w'ₖ - wₖ → s₀`. Then a subsequence of `(bₖ, w'ₖ)` converges
within `C`.

*Why true.* `y` is regular (`limitRowRadiusFloorLimitRegular`). Take `δ = 1/(64 n²)`. The
window transfer `limitRowSameTimeWindowTransfer` on `(-2, 0)` at the anchors `(bₖ, wₖ)`, then as
in `limitRowWindowSameTimeStageCapture` with `ρ' = ρ₁/(2n)`, `e = ρ₁/2`: `thm924` and a stage
on `(-ρ'²/8, T*/2)` about `y`, whose charts are static in the rows, so the targets are the
stage points `ψₖ(qₖ, w'ₖ - wₖ)` with `qₖ = ψₖ⁻¹(bₖ)` in a compact ball; since
`|s₀| ≤ δ ρ₁² = ρ'²/16 < ρ'²/8`, Claim 9.24.1(b) at `(s₀, q)` (`ParabolicStage.claim9241_ab`)
with the stage continuity (`parabolicStageChartEDist`, `lrsrc_stage_pointConvergesWithin`) and
the varying offsets (`limitRowGlueLocalTendsto`) give the convergence; back to `C` by the
backward half of the window transfer. -/
def LimitRowBackwardShortStepStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (b : ∀ k, (Z (φ (σ k))).M) (w : ℕ → ℝ)
      (y : R.flow.SpaceTime), (∀ k, w k ∈ Icc (-15 / 16 : ℝ) (-1 / 2)) →
      CentredLimitPointsConverge C σ w b y →
    ∀ ρ₁ : ℝ, 0 < ρ₁ → ρ₁ ≤ 1 →
      (∀ᶠ k in atTop, ENNReal.ofReal ρ₁ ≤ curvatureRadius (Z (φ (σ k))).S (b k)
        ((Z (φ (σ k))).T + w k)) →
    ∀ w' : ℕ → ℝ, (∀ k, w' k ∈ Icc (w k - δ * ρ₁ ^ 2) (w k)) →
    ∀ s₀ : ℝ, Tendsto (fun k => w' k - w k) atTop (𝓝 s₀) →
      ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ y' : R.flow.SpaceTime,
        CentredLimitPointsConverge C (σ ∘ μ) (fun k => w' (μ k)) (fun k => b (μ k)) y'

/-! ## The chain -/

/-- **(17-b-i) over (17-b-i-S)**: the chain of `N` short backward steps (module docstring). -/
theorem limitRowLinkBackwardShiftSubconverge_of_shortStep
    (hs : LimitRowBackwardShortStepStatement.{u} E) :
    LimitRowLinkBackwardShiftSubconvergeStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl vq b hv hd y' hy' hc'
    σ₀ hσ₀
  obtain ⟨c, hc0, hfloor⟩ := limitRowBackwardShiftRadiusFloor.{u} (E := E)
  obtain ⟨δ, hδ, hstep⟩ := hs
  set m : ℝ := min c 1 with hm
  have hm0 : 0 < m := lt_min hc0 one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1024 * δ * m ^ 2))
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  set w : ℕ → ℕ → ℝ := fun j k => uq k + j * ((vq k - uq k) / N) with hw
  have hwI : ∀ j : ℕ, j ≤ N → ∀ k, w j k ∈ Icc (uq k - (ρ / 32) ^ 2) (uq k) := by
    intro j hj k
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hd0 : vq k - uq k ≤ 0 := by linarith [(hv k).2]
    have hd1 : -(ρ / 32) ^ 2 ≤ vq k - uq k := by linarith [(hv k).1]
    have ht0 : 0 ≤ (j : ℝ) / N := by positivity
    have ht1 : (j : ℝ) / N ≤ 1 := (div_le_one hNpos).2 hj'
    have he : w j k = uq k + (j : ℝ) / N * (vq k - uq k) := by
      simp only [hw]
      ring
    rw [he]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hd0)]
  have hchain : ∀ j : ℕ, j ≤ N → ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∃ yj : R.flow.SpaceTime,
      CentredLimitPointsConverge C (σ ∘ μ) (fun k => w j (μ k)) (fun k => b (μ k)) yj := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨id, strictMono_id, y', ?_⟩
      have he : (fun k => w 0 (id k)) = uq := by
        funext k
        simp [hw]
      rw [he]
      exact hc'
    | succ j ih =>
      intro hj
      obtain ⟨μ, hμ, yj, hcj⟩ := ih (Nat.le_of_succ_le hj)
      have hfl' := hμ.tendsto_atTop.eventually hfl
      have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (m * ρ) ≤
          curvatureRadius (Z (φ (σ (μ k)))).S (b (μ k)) ((Z (φ (σ (μ k)))).T + w j (μ k)) := by
        filter_upwards [hfl'] with k hk
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfloor Y (Z (φ (σ (μ k)))) (a (μ k))
          (b (μ k)) (uq (μ k)) (w j (μ k)) ρ (hu (μ k)) hρ hρ1
          (hwI j (Nat.le_of_succ_le hj) (μ k)) hk (hd (μ k)))
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le
      have hwJ : ∀ k, w j (μ k) ∈ Icc (-15 / 16 : ℝ) (-1 / 2) := by
        intro k
        have h1 := hwI j (Nat.le_of_succ_le hj) (μ k)
        have h2 := hu (μ k)
        have hsq : (ρ / 32) ^ 2 ≤ 1 / 1024 := by nlinarith
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hgap : ∀ k, w (j + 1) (μ k) ∈
          Icc (w j (μ k) - δ * (m * ρ) ^ 2) (w j (μ k)) := by
        intro k
        have he : w (j + 1) (μ k) = w j (μ k) + (vq (μ k) - uq (μ k)) / N := by
          simp only [hw]
          push_cast
          ring
        have hd0 : vq (μ k) - uq (μ k) ≤ 0 := by linarith [(hv (μ k)).2]
        have hd1 : -(ρ / 32) ^ 2 ≤ vq (μ k) - uq (μ k) := by linarith [(hv (μ k)).1]
        have hlen : (ρ / 32) ^ 2 / N ≤ δ * (m * ρ) ^ 2 := by
          rw [div_le_iff₀ hNpos]
          have h1 : 1 ≤ 1024 * δ * m ^ 2 * N := by
            rwa [div_le_iff₀' (by positivity)] at hN
          nlinarith [sq_nonneg ρ]
        rw [he]
        constructor
        · have : -((ρ / 32) ^ 2 / N) ≤ (vq (μ k) - uq (μ k)) / N := by
            rw [neg_div', div_le_div_iff_of_pos_right hNpos]
            exact hd1
          linarith
        · have : (vq (μ k) - uq (μ k)) / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd0 hNpos.le
          linarith
      have hoff : Tendsto (fun k => w (j + 1) (μ k) - w j (μ k)) atTop (𝓝 (σ₀ / N)) := by
        have h := (hσ₀.comp hμ.tendsto_atTop).div_const (N : ℝ)
        refine h.congr fun k => ?_
        simp only [hw, Function.comp]
        push_cast
        ring
      obtain ⟨μ', hμ', yj', hc⟩ := hstep Y Z htol φ R C hlim (σ ∘ μ) (hσ.comp hμ)
        (fun k => b (μ k)) (fun k => w j (μ k)) yj hwJ hcj (m * ρ) (mul_pos hm0 hρ)
        (by nlinarith) hrad (fun k => w (j + 1) (μ k)) hgap (σ₀ / N) hoff
      exact ⟨μ ∘ μ', hμ.comp hμ', yj', hc⟩
  obtain ⟨μ, hμ, yN, hcN⟩ := hchain N le_rfl
  have he : (fun k => w N (μ k)) = fun k => vq (μ k) := by
    funext k
    simp only [hw]
    field_simp
    ring
  rw [he] at hcN
  exact ⟨μ, hμ, yN, hcN⟩

/-! ## Corollaries over (17-b-i-S) alone -/

/-- **(17-b) over (17-b-i-S) alone.** -/
theorem limitRowLinkBackwardShift_of_shortStep
    (hs : LimitRowBackwardShortStepStatement.{u} E) :
    LimitRowLinkBackwardShiftStatement.{u} E :=
  limitRowLinkBackwardShift_of_subconverge (limitRowLinkBackwardShiftSubconverge_of_shortStep hs)

/-- **(17-L) over (17-b-i-S) alone.** -/
theorem limitRowLinkStepCapture_of_shortStep
    (hs : LimitRowBackwardShortStepStatement.{u} E) :
    LimitRowLinkStepCaptureStatement.{u} E :=
  limitRowLinkStepCapture_of_shiftSubconverge
    (limitRowLinkBackwardShiftSubconverge_of_shortStep hs)

/-- **(17-Gen) over (17-b-i-S) alone**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_shortStep
    (hs : LimitRowBackwardShortStepStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_shiftSubconverge
    (limitRowLinkBackwardShiftSubconverge_of_shortStep hs) n

/-- **S1 leaf 17 (`n = 4`) over (17-b-i-S) alone.** -/
theorem centredLimitWindowLinkStepCapture_of_shortStep
    (hs : LimitRowBackwardShortStepStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_shiftSubconverge
    (limitRowLinkBackwardShiftSubconverge_of_shortStep hs)

end RicciFlow.Bamler.Structure
