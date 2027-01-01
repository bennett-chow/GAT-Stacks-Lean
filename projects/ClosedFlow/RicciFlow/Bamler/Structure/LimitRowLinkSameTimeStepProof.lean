/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLinkSameTimeSubconvergeProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowCaptureAssembly
import RicciFlow.Bamler.Structure.LimitRowRegularStarGood
import RicciFlow.Bamler.Structure.LimitRowGlueLocalTendstoTransfer
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren
import RicciFlow.Bamler.Structure.Thm1560NashBallKidsProof
import RicciFlow.Bamler.Structure.BadRowSlabSettingTransfer

/-! # (17-a-i-S) one same-time capture step, over a window transfer and a window stage capture

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202; Claim 9.24.1,
l.6232–6275) and Theorem 9.31(c); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines
7127–7131. Target: `LimitRowLinkSameTimeStepStatement E`
(`LimitRowLinkSameTimeSubconvergeProof.lean`, J131).

`limitRowLinkSameTimeStep_of_children` (proved here) closes the step over two children; (W) is
proved here (`limitRowSameTimeWindowTransfer`), so `limitRowLinkSameTimeStep_of_stageCapture`
and `limitRowLinkSameTimeCapture_of_stageCapture` rest on (S) alone:

* (W) `LimitRowSameTimeWindowTransferStatement`: convergence within `C` along `σ` at times in a
  window `(a₀, 0)` moves to a window `Setting` of a far tail `M` of `φ ∘ σ`
  (`IsLimitRowSlabLimit.exists_setting_restrict`, `isLimitRowSlabLimit_subseq`,
  `centredLimitPointsConverge_toSubseq`, `restrictCorrespondence_pointConvergesWithin_of_mem`;
  the glue of `limitRowUpperPassAlong`), and window convergence along a further subsequence `ν`
  moves back to convergence within `C` along `k ↦ σ (ν k + M)`
  (`pointConvergesWithin_of_restrictIndexedWindow` and the inverse transport of
  `thm1528SubseqCorrespondence`);
* (S) `LimitRowWindowSameTimeStageCaptureStatement`: on such a window, an anchor sequence
  `zₖ → z` with `r_Rm(zₖ) > e ≥ n ρ'` and `[t(z) - ρ'², t(z) + ρ'²] ⊂ (a₀, 0)`: targets within
  `ρ'/4` of `zₖ` in the row metric at the same time subconverge within the window
  correspondence (the template `limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children`
  with no time shift: `selbr_window_rows_thm924`, `thm924`, `exists_parabolicStage`,
  `ParabolicStage.claim9241_ab` at `σ₀ = 0`, `parabolicStageBallCapture` at `ρ'' = ρ'/4`,
  `parabolicStageChartEDist`, `lrsrc_stage_pointConvergesWithin`).

The glue takes the window `(-2, 0)` (the anchor times lie in `[-7/8, -1/2]`), `ρ' = ρ/(2n)`,
`e = ρ/2 < ρ ≤ r_Rm(aₖ)` (`selbrRowRadius` is `r_Rm` at `T + s`), and the targets within
`ρ/(64n) ≤ ρ'/4 = ρ/(8n)`.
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

/-! ## The children -/

variable (E) in
/-- **Child (W): window transfer.** Let `(φ, R, C)` be an `𝔽`-limit of limit rows with
tolerances `→ 0`, and let row points `aₖ` of `φ ∘ σ` at relative times `uₖ ∈ (a₀, 0)` converge
within `C` along `σ` to `y∞` with `t(y∞) ∈ (a₀, 0)`. Then for some far tail `M`: the slabs of
the tail start below `a₀`; the tail window family on `(a₀, 0)` satisfies `Setting`; the anchors
are window points `zs k` (time `u_{k+M}`, manifold point `a_{k+M}`) converging within the window
correspondence to a window point `z` with `t(z) = t(y∞)`; and conversely every window
convergence along a further subsequence `ν` of window points `ys i` (times `s i`, manifold
points `x i`) gives convergence within `C` along `i ↦ σ (ν i + M)` of `(x, s)`.

*Why true.* Forward: the glue of `limitRowUpperPassAlong` (`centredLimitPointsConverge_toSubseq`,
`isLimitRowSlabLimit_subseq`, `exists_setting_restrict`, `pointConvergesWithin_of_tail` shift by
`M`, `restrictCorrespondence_pointConvergesWithin_of_mem`; all times lie in `(a₀, 0)`).
Backward: `pointConvergesWithin_of_restrictIndexedWindow` (the window `(a₀, 0)` lies in the
limit domain `Iic 0`; `ConvergesWithinOnCompacts` and `H`-concentration from the slab limit),
then the `HEq` transport of `thm1528SubseqCorrespondence` back to `C.reindex (Option.map σ)`
(inverse of `centredLimitPointsConverge_toSubseq`) and `pointConvergesWithin_reindex_comp`. -/
def LimitRowSameTimeWindowTransferStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a : ∀ k, (Z (φ (σ k))).M) (uq : ℕ → ℝ)
      (yinf : R.flow.SpaceTime) (a₀ : ℝ), (∀ k, uq k ∈ Ioo a₀ 0) →
      (yinf.time : ℝ) ∈ Ioo a₀ 0 → CentredLimitPointsConverge C σ uq a yinf →
    ∃ M : ℕ, (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) ∧
      Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
        (bamlerHn (Module.finrank ℝ E)) ∧
      (∃ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = yinf.time ∧
        (∀ k, ((zs k).time : ℝ) = uq (k + M) ∧
          (show (Z (φ (σ (k + M)))).M from (zs k).point.val) = a (k + M)) ∧
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0)) ∧
      ∀ ν : ℕ → ℕ, StrictMono ν → ∀ (s : ℕ → ℝ) (x : ∀ i, (Z (φ (σ (ν i + M)))).M)
        (y : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (ys : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν i))).flow.SpaceTime),
        (∀ i, ((ys i).time : ℝ) = s i ∧
          (show (Z (φ (σ (ν i + M)))).M from (ys i).point.val) = x i) →
        ((lrwcC Z φ R C σ M a₀).reindex (Option.map ν)).PointConvergesWithin
          (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).time)
          (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).point)
          (∅ ∩ Ioo a₀ 0) →
        ∃ y' : R.flow.SpaceTime, CentredLimitPointsConverge C (fun i => σ (ν i + M)) s x y'

variable (E) in
/-- **Child (S): the window stage capture at the anchor time** (Bamler II Theorem 9.24 and the
stage capture of Claim 9.24.1, l.6232–6275). On a window `Setting` of the tail `M` of `φ ∘ σ`,
let window points `zs k → z` within the window correspondence, `0 < ρ'`, `ρ'² ≤ 1`,
`n ρ' ≤ e`, `a₀ + ρ'² < t(z) < -ρ'²`, and eventually `r_Rm(zs k) > e` (`selbrRowRadius`). If
eventually the row points `b k` lie within `ρ'/4` of `zs k` in `g(T + t(zs k))`, then along a
subsequence `ν` the window points at the times `t(zs (ν i))` and manifold points `b (ν i)`
converge within the window correspondence.

*Why true.* `limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` with no time shift:
`selbr_window_rows_thm924` (scale `ρ'/2`) and `thm924` give `z ∈ ℛ` with an unscathed
neighbourhood and a parabolic stage with capture radius `3ρ'/8` (`exists_parabolicStage`);
`ParabolicStage.claim9241_ab` at `σ₀ = 0`; `parabolicStageBallCapture` at `ρ'' = ρ'/4 < 5ρ'/16`
writes the targets (in the regular slice ball, as the window slices carry the row metric) as
stage points `qₖ` in a compact ball; along a subsequence `qₖ → y` and
`lrsrc_stage_pointConvergesWithin` with `parabolicStageChartEDist` give the convergence; the
stage charts at `σ₀ = 0` read the targets themselves. -/
def LimitRowWindowSameTimeStageCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a₀ : ℝ) (M : ℕ),
      (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
        (bamlerHn (Module.finrank ℝ E)) →
    ∀ (ρ' e : ℝ), 0 < ρ' → ρ' ^ 2 ≤ 1 → (Module.finrank ℝ E : ℝ) * ρ' ≤ e →
    ∀ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
      a₀ + ρ' ^ 2 < (z.time : ℝ) → (z.time : ℝ) < -ρ' ^ 2 →
      (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
        (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) →
      (∀ᶠ k in atTop, ENNReal.ofReal e <
        selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) →
    ∀ b : ∀ k, (Z (φ (σ (k + M)))).M,
      (∀ᶠ k in atTop, riemannianEDistOf
        ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ)))
        (show (Z (φ (σ (k + M)))).M from (zs k).point.val) (b k) <
          ENNReal.ofReal (ρ' / 4)) →
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (y : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (ys : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν i))).flow.SpaceTime),
      (∀ i, ((ys i).time : ℝ) = (zs (ν i)).time ∧
        (show (Z (φ (σ (ν i + M)))).M from (ys i).point.val) = b (ν i)) ∧
      ((lrwcC Z φ R C σ M a₀).reindex (Option.map ν)).PointConvergesWithin
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).time)
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).point)
        (∅ ∩ Ioo a₀ 0)

/-! ## Child (W), proved -/

/-- **The inverse of `centredLimitPointsConverge_toSubseq`**: convergence of row points of
`φ ∘ ψ` within `thm1528SubseqCorrespondence Z φ R C ψ` is convergence along `ψ` within `C`. -/
theorem lrsts_of_toSubseq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {ψ : ℕ → ℕ} {s : ℕ → ℝ} {q : ∀ n, (Z (φ (ψ n))).M}
    {p : R.flow.SpaceTime} (xs : ∀ n, (Z ((φ ∘ ψ) n)).slabPair.flow.SpaceTime)
    (hxs : ∀ n, ((xs n).time : ℝ) = s n ∧ Subtype.val (xs n).point = q n)
    (h : LimitRowPointConverges (thm1528SubseqCorrespondence Z φ R C ψ) p xs) :
    CentredLimitPointsConverge C ψ s q p := by
  refine ⟨xs, hxs, ?_⟩
  refine pointConvergesWithin_heq_transport (thm1528_subseq_domains_eq Z φ ψ).symm
    (thm1528_subseq_family_heq Z φ ψ R).symm (thm1528SubseqCorrespondence_heq Z φ R C ψ).symm
    (X₂ := limitRowFamilyPoint p xs) ?_ h
  refine Function.hfunext rfl fun o o' ho => ?_
  obtain rfl := eq_of_heq ho
  cases o <;> rfl

/-- **Child (W), proved** (see its docstring): the glue of `limitRowUpperPassAlong` forward,
`limitRowGlueLocalTendstoTransfer` and `thm1528SubseqCorrespondence_comp` backward. -/
theorem limitRowSameTimeWindowTransfer : LimitRowSameTimeWindowTransferStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ σ hσ a uq yinf a₀ hu hy hconv
  obtain ⟨xs, hxs, hb⟩ := centredLimitPointsConverge_toSubseq hconv
  have hZ' := isLimitRowSlabLimit_subseq hZ hσ
  obtain ⟨M, hM⟩ := hZ'.exists_setting_restrict hlim a₀
  obtain ⟨hlt, hS⟩ := hM M le_rfl
  have hκM : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XB := limitRowFamilyPoint (Z := Z) (φ := (φ ∘ σ)) (R := R) yinf xs with hXB
  have htB : ∀ o : Option ℕ, ((XB (o.map (fun k => k + M))).time : ℝ) ∈ Ioo a₀ 0 := by
    intro o
    cases o with
    | none => exact hy
    | some k =>
      change ((xs (k + M)).time : ℝ) ∈ Ioo a₀ 0
      rw [(hxs (k + M)).1]
      exact hu _
  have hwB := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z (φ ∘ σ) R M)
    ((thm1528SubseqCorrespondence Z φ R C σ).reindex (Option.map (fun k => k + M))) (Ioo a₀ 0)
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).time) htB
    (fun o : Option ℕ => (XB (o.map (fun k => k + M))).point) ∅ (hb.comp_strictMono hκM)
  let WB : ∀ o, (limitRowWindow Z (φ ∘ σ) R M a₀ o).flow.SpaceTime := fun o =>
    ⟨⟨(XB (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z (φ ∘ σ) R M o).subset (XB (o.map (fun k => k + M))).time.2, htB o⟩,
        (XB (o.map (fun k => k + M))).time.2⟩⟩, (XB (o.map (fun k => k + M))).point⟩
  have hWB : (lrwcC Z φ R C σ M a₀).PointConvergesWithin
      (fun o => (extend (WB none) (fun n => WB (some n)) o).time)
      (fun o => (extend (WB none) (fun n => WB (some n)) o).point) (∅ ∩ Ioo a₀ 0) := by
    have he : WB = extend (WB none) (fun n => WB (some n)) := by
      funext o
      cases o <;> rfl
    exact (pointConvergesWithin_congr he _).mp hwB
  refine ⟨M, hlt, hS, ⟨WB none, fun n => WB (some n), rfl,
    fun k => ⟨(hxs (k + M)).1, (hxs (k + M)).2⟩, hWB⟩, ?_⟩
  intro ν hν s x y ys hys hyc
  obtain ⟨⟨ty, ⟨⟨hty1, hty2⟩, hty3⟩⟩, py⟩ := y
  let yR : R.flow.SpaceTime := ⟨⟨ty, hty3⟩, py⟩
  let xs' : ∀ k, (Z ((φ ∘ σ) (ν k + M))).slabPair.flow.SpaceTime := fun k =>
    ⟨⟨((ys k).time : ℝ), (ys k).time.2.2⟩, (ys k).point⟩
  have h1 := limitRowGlueLocalTendstoTransfer Y Z hlim (φ ∘ σ) R
    (thm1528SubseqCorrespondence Z φ R C σ) hZ' a₀ M hlt hS ν hν yR hty2 ys hyc xs'
    (Eventually.of_forall fun k => ⟨rfl, rfl⟩)
  have h2 : CentredLimitPointsConverge (thm1528SubseqCorrespondence Z φ R C σ)
      (fun k => ν k + M) s x yR :=
    ⟨xs', fun k => ⟨(hys k).1, (hys k).2⟩, h1⟩
  obtain ⟨xs'', hxs'', h3⟩ := centredLimitPointsConverge_toSubseq h2
  rw [thm1528SubseqCorrespondence_comp] at h3
  exact ⟨yR, lrsts_of_toSubseq (ψ := σ ∘ fun k => ν k + M) xs'' hxs'' h3⟩

/-! ## The step over the children -/

/-- **(17-a-i-S) over (W) and (S)** (see the module docstring). -/
theorem limitRowLinkSameTimeStep_of_children
    (hW : LimitRowSameTimeWindowTransferStatement.{u} E)
    (hC : LimitRowWindowSameTimeStageCaptureStatement.{u} E) :
    LimitRowLinkSameTimeStepStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a uq yinf hu hconv ρ hρ hρ1 hfl b hd
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  -- the limit time lies in `[-7/8, -1/2]`
  have htime : Tendsto uq atTop (𝓝 (yinf.time : ℝ)) := by
    obtain ⟨xs, hxs, hc⟩ := hconv
    exact hc.1.congr fun n => (hxs n).1
  have hyI : (yinf.time : ℝ) ∈ Icc (-7 / 8 : ℝ) (-1 / 2) :=
    isClosed_Icc.mem_of_tendsto htime (Eventually.of_forall hu)
  -- the window `(-2, 0)` of a far tail
  obtain ⟨M, hlt, hS, ⟨z, zs, hzt, hzs, hzc⟩, hback⟩ := hW Y Z htol φ R C hlim σ hσ a uq yinf
    (-2) (fun k => ⟨by linarith [(hu k).1], by linarith [(hu k).2]⟩)
    ⟨by linarith [hyI.1], by linarith [hyI.2]⟩ hconv
  -- the scale `ρ' = ρ/(2n)` and the threshold `e = ρ/2`
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = ρ / (2 * (Module.finrank ℝ E : ℝ)) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
  have hρ'h : ρ' ≤ 1 / 2 := by
    rw [hρ', div_le_iff₀ (by positivity)]
    nlinarith
  have hρ'sq : ρ' ^ 2 ≤ 1 / 4 := by nlinarith
  have hne : (Module.finrank ℝ E : ℝ) * ρ' ≤ ρ / 2 := by
    refine le_of_eq ?_
    rw [hρ', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (ρ / 2) <
      selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ) := by
    filter_upwards [(tendsto_add_atTop_nat M).eventually hfl] with k hk
    obtain ⟨h1, h2⟩ := hzs k
    change ENNReal.ofReal (ρ / 2) < curvatureRadius (Z (φ (σ (k + M)))).S
      (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
      ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ))
    rw [h2, h1]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ).2 (by linarith)).trans_le hk
  have hdist : ∀ᶠ k in atTop, riemannianEDistOf
      ((Z (φ (σ (k + M)))).S.base.metric ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ)))
      (show (Z (φ (σ (k + M)))).M from (zs k).point.val) (b (k + M)) <
        ENNReal.ofReal (ρ' / 4) := by
    refine Eventually.of_forall fun k => ?_
    obtain ⟨h1, h2⟩ := hzs k
    rw [h2, h1]
    refine (hd (k + M)).trans_le (ENNReal.ofReal_le_ofReal ?_)
    rw [hρ', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the window stage capture, and back to convergence within `C`
  obtain ⟨ν, hν, y, ys, hys, hyc⟩ := hC Y Z htol φ R C hlim σ hσ (-2) M hlt hS ρ' (ρ / 2)
    hρ'0 (by linarith) hne z zs (by rw [hzt]; linarith [hyI.1])
    (by rw [hzt]; linarith [hyI.2]) hzc hrad (fun k => b (k + M)) hdist
  obtain ⟨y', hy'⟩ := hback ν hν (fun i => uq (ν i + M)) (fun i => b (ν i + M)) y ys
    (fun i => ⟨(hys i).1.trans (hzs (ν i)).1, (hys i).2⟩) hyc
  exact ⟨fun i => ν i + M, fun i j h => Nat.add_lt_add_right (hν h) M, y', hy'⟩

/-- **(17-a-i) over (W) and (S)**: `limitRowLinkSameTimeSubconverge_of_step`. -/
theorem limitRowLinkSameTimeSubconverge_of_children
    (hW : LimitRowSameTimeWindowTransferStatement.{u} E)
    (hC : LimitRowWindowSameTimeStageCaptureStatement.{u} E) :
    LimitRowLinkSameTimeSubconvergeStatement.{u} E :=
  limitRowLinkSameTimeSubconverge_of_step (limitRowLinkSameTimeStep_of_children hW hC)

/-- **(17-a-i-S) over (S) alone**: (W) is `limitRowSameTimeWindowTransfer`. -/
theorem limitRowLinkSameTimeStep_of_stageCapture
    (hC : LimitRowWindowSameTimeStageCaptureStatement.{u} E) :
    LimitRowLinkSameTimeStepStatement.{u} E :=
  limitRowLinkSameTimeStep_of_children limitRowSameTimeWindowTransfer hC

/-- **(17-a) over (S) alone.** -/
theorem limitRowLinkSameTimeCapture_of_stageCapture
    (hC : LimitRowWindowSameTimeStageCaptureStatement.{u} E) :
    LimitRowLinkSameTimeCaptureStatement.{u} E :=
  limitRowLinkSameTimeCapture_of_step (limitRowLinkSameTimeStep_of_stageCapture hC)

/-- **(17-a) over (W) and (S)**: `limitRowLinkSameTimeCapture_of_step`. -/
theorem limitRowLinkSameTimeCapture_of_children
    (hW : LimitRowSameTimeWindowTransferStatement.{u} E)
    (hC : LimitRowWindowSameTimeStageCaptureStatement.{u} E) :
    LimitRowLinkSameTimeCaptureStatement.{u} E :=
  limitRowLinkSameTimeCapture_of_step (limitRowLinkSameTimeStep_of_children hW hC)

end RicciFlow.Bamler.Structure
