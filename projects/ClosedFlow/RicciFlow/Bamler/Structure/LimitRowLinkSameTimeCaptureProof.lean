/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkStepCaptureGenProof

/-! # (17-a) same-time capture, over one convergence child

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202; Claim 9.24.1,
l.6232–6275); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target:
`LimitRowLinkSameTimeCaptureStatement E` (`CentredLimitWindowLinkStepCaptureGenProof.lean`, J109).

The conclusion of (17-a) has two parts: a subsequence of the targets `(bₖ, uₖ)` converges within
`C`, and the limit is regular. The second part is proved here, the first is one child:

* (17-a-i) `LimitRowLinkSameTimeSubconvergeStatement` (open): the binders of (17-a); a subsequence
  of `(bₖ, uₖ)` converges within `C` to some point of the limit.
* the existing `limitRowRadiusFloorLimitRegular` (`RowSliceGoodLimitRegularGenBridge.lean`,
  proved): a within-`C` limit, at a negative time, of row points with a row-radius floor
  `ρ > 0` is regular (Bamler II Definition 9.30, Theorems 9.31(a) and 9.24).
* `LimitRow.curvatureRadius_half_of_edist_lt` (proved): `r_Rm(a, t) ≥ ρ` and `d_t(a, b) < ρ/2`
  give `r_Rm(b, t) ≥ ρ/2` (the parabolic ball of radius `r < ρ/2` about `(b, t)` lies in the one of
  radius `r + ρ/2 < ρ` about `(a, t)`).

`limitRowLinkSameTimeCapture_of_subconverge`: the targets have `r_Rm ≥ ρ/2` (as `ρ/32 < ρ/2`);
their limit has time `≤ -1/2 < 0` (the times `uₖ ≤ -1/2` converge to it); so it is regular.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child -/

variable (E) in
/-- **Child (17-a-i): same-time subconvergence** (Bamler II, arXiv:2008.09298v2, Theorem 9.24
l.6202 and the stage capture in the proof of Claim 9.24.1, l.6232–6275). The binders of (17-a)
(`LimitRowLinkSameTimeCaptureStatement`). Then a subsequence of the targets `(bₖ, uₖ)` converges
within `C` to some point of the limit (no regularity claimed).

*Why true.* It is (17-a) with the conclusion `y' ∈ ℛ` dropped. Route: Theorem 9.24 at the anchors
(`selbr_window_rows_thm924` at a scale `ρ' ≤ ρ/(2n)` with `e = ρ/2`, then `thm924`) gives a stage
on `P°(yinf; ρ'/2, …)`; the stage capture (`parabolicStageBallCapture`) writes targets within
`ρ'/4` of the anchors as stage points `ψₖ(qₖ)` with `qₖ` in a compact ball, and along a
subsequence `qₖ → q` and `(bₖ, uₖ) → χ(0, q)` (Claim 9.24.1(b), `parabolicStageChartEDist`,
`lrsrc_stage_pointConvergesWithin`). For `n` with `ρ/32 ≥ ρ'/4` the targets are reached by a
midpoint chain (`closedSource_exists_half_point`) inside `B(aₖ, ρ/32)`, where `r_Rm ≥ ρ/2`
(`LimitRow.curvatureRadius_half_of_edist_lt`); each link's anchor is the previous link's limit,
and this statement needs no regularity of the anchors. -/
def LimitRowLinkSameTimeSubconvergeStatement : Prop :=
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
      ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ y' : R.flow.SpaceTime,
        CentredLimitPointsConverge C (σ ∘ μ') (fun k => uq (μ' k)) (fun k => b (μ' k)) y'

/-! ## The curvature radius at nearby points -/

/-- **The curvature radius at a nearby point.** If `r_Rm(a, t) ≥ ρ` and `d_t(a, b) < ρ/2`, then
`r_Rm(b, t) ≥ ρ/2`: for `0 < r < ρ/2` the parabolic ball `B_t(b, r) × [t - r², t + r²]` lies in
`B_t(a, r + ρ/2) × [t - (r + ρ/2)², t + (r + ρ/2)²]`, where `|Rm| ≤ (r + ρ/2)⁻² ≤ r⁻²`. -/
theorem LimitRow.curvatureRadius_half_of_edist_lt {Y : ℝ} (Zi : LimitRow.{u} E Y)
    {a b : Zi.M} {t ρ : ℝ} (hρ : 0 < ρ) (ha : ENNReal.ofReal ρ ≤ curvatureRadius Zi.S a t)
    (hab : riemannianEDistOf (Zi.S.base.metric t) a b < ENNReal.ofReal (ρ / 2)) :
    ENNReal.ofReal (ρ / 2) ≤ curvatureRadius Zi.S b t := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨r, -, hcr, hrρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hr : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) hcr)
  have hrρ' : r < ρ / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hrρ
  have hA : IsCurvatureRadius Zi.S a t (r + ρ / 2) :=
    isCurvatureRadius_of_lt Zi.S (by positivity)
      (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)) ha)
  have hB : IsCurvatureRadius Zi.S b t r := by
    refine ⟨hr, fun s hs hst y hy => ?_⟩
    have hsq : r ^ 2 ≤ (r + ρ / 2) ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
    have hay : riemannianEDistOf (Zi.S.base.metric t) a y < ENNReal.ofReal (r + ρ / 2) := by
      calc riemannianEDistOf (Zi.S.base.metric t) a y
          ≤ riemannianEDistOf (Zi.S.base.metric t) a b +
              riemannianEDistOf (Zi.S.base.metric t) b y :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal r := ENNReal.add_lt_add hab hy
        _ = ENNReal.ofReal (r + ρ / 2) := by
            rw [← ENNReal.ofReal_add (by positivity) hr.le, add_comm]
    calc _ ≤ (r + ρ / 2)⁻¹ ^ 2 := hA.2 s hs (hst.trans hsq) y hay
      _ ≤ r⁻¹ ^ 2 := by
          gcongr
          linarith
  have hle : ENNReal.ofReal r ≤ curvatureRadius Zi.S b t := hB.le_radius
  exact lt_of_lt_of_le hcr hle

/-! ## (17-a) over the child -/

/-- **(17-a) over (17-a-i)** (see the module docstring). The radius floor of the targets holds
from the index `N` of the anchor floor on; the subsequence is shifted by `N`. -/
theorem limitRowLinkSameTimeCapture_of_subconverge
    (hsub : LimitRowLinkSameTimeSubconvergeStatement.{u} E) :
    LimitRowLinkSameTimeCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl b hd
  obtain ⟨μ', hμ', y', hc'⟩ :=
    hsub Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl b hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hμ'.tendsto_atTop.eventually hfl)
  have hshift : StrictMono fun k : ℕ => k + N := fun _ _ h => Nat.add_lt_add_right h N
  set ν : ℕ → ℕ := fun k => μ' (k + N) with hν
  have hνm : StrictMono ν := hμ'.comp hshift
  have hc : CentredLimitPointsConverge C (σ ∘ ν) (fun k => uq (ν k)) (fun k => b (ν k)) y' :=
    hc'.comp hshift
  have htime : (y'.time : ℝ) ≤ -1 / 2 := by
    obtain ⟨xs, hxs, hpc⟩ := hc
    have ht : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (y'.time : ℝ)) := hpc.1
    refine le_of_tendsto' ht fun n => ?_
    rw [(hxs n).1]
    exact (hu (ν n)).2
  refine ⟨ν, hνm, y', limitRowRadiusFloorLimitRegular Y Z htol φ R C hlim (ρ / 2)
    (by positivity) (σ ∘ ν) (hσ.comp hνm) (fun k => uq (ν k)) (fun k => b (ν k)) (fun k => ?_)
    y' (by linarith) hc, hc⟩
  exact (Z (φ (σ (ν k)))).curvatureRadius_half_of_edist_lt hρ (hN (k + N) (Nat.le_add_left N k))
    ((hd (ν k)).trans_le (ENNReal.ofReal_le_ofReal (by linarith)))

end RicciFlow.Bamler.Structure
