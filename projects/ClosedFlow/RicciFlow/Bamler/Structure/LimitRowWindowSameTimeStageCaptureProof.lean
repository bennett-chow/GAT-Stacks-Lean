/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLinkSameTimeStepProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureRows
import RicciFlow.Bamler.Structure.ParabolicStageBallCapture
import RicciFlow.Bamler.Structure.LimitRowWindowStageRowBall

/-! # (S) the window stage capture at the anchor time, proved

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202) and the stage
capture in the proof of Claim 9.24.1 (l.6232–6275). Target:
`LimitRowWindowSameTimeStageCaptureStatement E` (`LimitRowLinkSameTimeStepProof.lean`, J140).

`limitRowWindowSameTimeStageCapture` proves (S) outright. It is the stage part of
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children` with no time shift (`σ₀ = 0`):

* the rows hypotheses at `zs k`, scale `ρ'/2` (`selbr_window_rows_thm924`), and Theorem 9.24
  (`thm924`) at `z`: `z` is regular, `P°(z; ρ'/2, -(ρ'/2)², T*) ⊆ ℛ*` is unscathed,
  `0 < T* ≤ (ρ'/2)²`;
* a parabolic stage on `(-ρ'²/8, T*/2)` with capture radius `r₁ = 3ρ'/8`
  (`exists_parabolicStage`), and Claim 9.24.1 (a), (b) on it at `D₁ = r₁`
  (`ParabolicStage.claim9241_ab`, `ns = id`);
* the targets are window points in the regular slice ball `B(zs k, ρ'/4)` at the time `t(zs k)`
  (`LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt`), hence stage points `ψ_k(q_k)` with
  `q_k ∈ B_{g′_0}(x′, 5ρ'/16)` (`parabolicStageBallCapture`); along a subsequence `q_k → y`, and
  Claim 9.24.1(b) at `(0, y)` with the stage continuity (`parabolicStageChartEDist`,
  `lrsrc_stage_pointConvergesWithin`) gives the convergence. At `σ₀ = 0` the stage points are the
  targets themselves, at the times `t(zs k)`.

Corollaries: (17-a-i-S) `limitRowLinkSameTimeStep`, (17-a-i) `limitRowLinkSameTimeSubconverge`
and (17-a) `limitRowLinkSameTimeCapture`.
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

/-- Equal window points have equal manifold points. -/
private theorem lrwst_point_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ} {w₁ w₂ : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime}
    (h : w₁ = w₂) :
    (show (Z (φ (σ (k + M)))).M from w₁.point.val) =
      (show (Z (φ (σ (k + M)))).M from w₂.point.val) := by
  subst h
  rfl

/-- **(S), proved** (see the module docstring). -/
theorem limitRowWindowSameTimeStageCapture :
    LimitRowWindowSameTimeStageCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ σ hσ a₀ M hlt hS ρ' e hρ' hρ1 hne z zs hlo hhi hconv hrad b hb
  have hρsq : 0 < ρ' ^ 2 := by positivity
  have ha₀ : a₀ < 0 := by linarith
  have hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial := limitRowWindow_nontrivial ha₀ hlt hS
  -- the rows hypotheses at `zs k`, scale `ρ'/2`, and Theorem 9.24 at `z`
  obtain ⟨α, hα, hP⟩ := selbr_window_rows_thm924 hlim (isLimitRowSlabLimit_subseq hZ hσ) hS hIn
    (extend z zs) hconv hρ' hρ1 hne hlo hhi hrad
  have h4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  obtain ⟨-, h, Tstar, hTs, hsub, hU, -, -⟩ := thm924 hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' z zs hconv
    ⟨-ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    (ρ' / 2) ((ρ' / 2) ^ 2) ((ρ' / 2) ^ 2) ((ρ' / 2) ^ 2)⁻¹ α (half_pos hρ') (by positivity)
    (by positivity) hα hP
  -- the constants: the stage window `(-T₁, b₁)`, `b₁ = T*/2`, radius `r₁ = 3ρ'/8`
  have hTpos : 0 < Tstar := hTs.1
  have hTle : Tstar ≤ ρ' ^ 2 / 4 := h4 ▸ hTs.2
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = Tstar / 2 := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = ρ' ^ 2 / 8 := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, r₁ = 3 * ρ' / 8 := ⟨_, rfl⟩
  have hb0 : 0 < b₁ := by rw [hb₁]; linarith
  have hbT : b₁ < Tstar := by rw [hb₁]; linarith
  have hT₁0 : 0 < T₁ := by rw [hT₁]; positivity
  have hT₁le : T₁ < (ρ' / 2) ^ 2 := by rw [hT₁, h4]; linarith
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have hr₁D : r₁ < ρ' / 2 := by rw [hr₁]; linarith
  -- the stage of the rows on `(-T₁, b₁)` with capture radius `r₁`
  obtain ⟨St⟩ := exists_parabolicStage (a := -T₁) (b := b₁) (r := r₁) hS hS.ordConnected_times
    hIn hS.regularPartsCompatible' z zs hconv (half_pos hρ') hα hP (by linarith) (by linarith)
    hb0 (by linarith)
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    ⟨(z.time : ℝ) + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    hr₁0 hr₁D
  -- Claim 9.24.1 (a), (b) on the stage at `D₁ = r₁`, `T₁⁻ = T₁`, `T₁⁺ = b₁`
  have hinc : Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ r₁ T₁ b₁ ⊆
      Subtype.val '' (lrwcRS hS hIn).openParabolicNbhd ⟨z, h⟩ (ρ' / 2) ((ρ' / 2) ^ 2) Tstar :=
    image_mono ((RicciFlowSpacetime.openParabolicNbhd_mono_right _ _ hbT.le).trans
      (RicciFlowSpacetime.openParabolicNbhd_mono hr₁D.le hT₁le.le))
  have hU₁ : (lrwcRS hS hIn).IsOpenUnscathed ⟨z, h⟩ r₁ T₁ b₁ :=
    (hU.mono_right hbT.le).mono hr₁D.le hT₁le.le
  obtain ⟨κ, hκ, X, -, -, -, -, hb9, -⟩ := ParabolicStage.claim9241_ab hS hconv St
    strictMono_id h hr₁0 hT₁0 hb0 le_rfl le_rfl le_rfl
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    ⟨(z.time : ℝ) + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    hU₁ (hinc.trans hsub)
  -- the targets as window points in the regular slice ball `B(zs k, ρ'/4)`
  have hex : ∀ᶠ k in atTop, ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) = b k := by
    filter_upwards [hb] with k hk
    obtain ⟨hz, w, hw, hwb, hwy⟩ := LimitRow.exists_mem_sliceBall_of_riemannianEDistOf_lt
      (Z (φ (σ (k + M)))) a₀ (hlt k) (hS.ordConnected_times (some k)) (hIn (some k))
      (hS.regularPartsCompatible' (some k)) (zs k) _ hk
    refine ⟨w, ?_, hwy⟩
    rw [regularSliceBall,
      dite_eq_left (show zs k ∈ (lrwcP Z φ R σ M a₀ (some k)).flow.regularPart from hz)]
    exact ⟨⟨w, hw⟩, hwb, rfl⟩
  have hpick : ∀ k, ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      (∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) = b k) →
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) = b k := fun k => by
    by_cases hk : ∃ v : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime,
      v ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from v.point.val) = b k
    · exact ⟨hk.choose, fun _ => hk.choose_spec⟩
    · exact ⟨zs k, fun h' => absurd h' hk⟩
  choose v hv' using hpick
  have hv : ∀ᶠ k in atTop,
      v k ∈ regularSliceBall hS.ordConnected_times hIn hS.regularPartsCompatible' (some k)
        (zs k) (ρ' / 4) ∧
      (show (Z (φ (σ (k + M)))).M from (v k).point.val) = b k :=
    hex.mono fun k hk => hv' k hk
  -- their stage points
  have hsubT : Tendsto St.sub atTop atTop := St.strictMono_sub.tendsto_atTop
  obtain ⟨q, hq⟩ := parabolicStageBallCapture St (by linarith) hb0.le (ρ'' := ρ' / 4)
    (r' := 5 * ρ' / 16) (by positivity) (by linarith) (by rw [hr₁]; linarith)
    (fun k => v (St.sub k)) ((hsubT.eventually hv).mono fun k hk => hk.1)
  have hιT : Tendsto (fun j => St.sub (κ j)) atTop atTop :=
    hsubT.comp hκ.tendsto_atTop
  have hall := (hκ.tendsto_atTop.eventually hq).and (hιT.eventually hv)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  -- a convergent subsequence of the stage points
  have : TopologicalSpace.MetrizableSpace St.Q := Manifold.metrizableSpace (𝓡 St.dim) St.Q
  have hK : IsCompact (closure (riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩
      (5 * ρ' / 16))) := (St.ball _ (by rw [hr₁]; linarith)).1
  obtain ⟨y, -, ν, hν, hlimq⟩ := hK.tendsto_subseq (x := fun j => q (κ (j + N)))
    fun j => subset_closure (hN (j + N) (by omega)).1.1
  have hμ : StrictMono fun i => ν i + N := fun i j hij => Nat.add_lt_add_right (hν hij) N
  have hlimq' : Tendsto (fun i => q (κ (ν i + N))) atTop (𝓝 y) := hlimq
  -- `y ∈ B_{g′_0}(x′, r₁)`
  have hyball : y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ := by
    obtain ⟨i, hi⟩ := (hlimq'.eventually (eventually_riemannianEDistOf_lt (St.limit 0) y
      (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ρ' / 16)))).exists
    have hqi := (hN (ν i + N) (by omega)).1.1
    change riemannianEDistOf _ _ _ < _
    calc _ ≤ _ := riemannianEDistOf_triangle (St.limit 0) ⟨St.center, St.center_mem⟩
          (q (κ (ν i + N))) y
      _ < ENNReal.ofReal (5 * ρ' / 16) + ENNReal.ofReal (ρ' / 16) := by
          rw [riemannianEDistOf_comm (St.limit 0) (q (κ (ν i + N))) y]
          exact ENNReal.add_lt_add hqi hi
      _ = ENNReal.ofReal r₁ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr₁]
          congr 1
          ring
  -- Claim 9.24.1(b) at `(0, y)` moved to the stage points of the targets
  have hσI : (0 : ℝ) ∈ Icc (-T₁) b₁ := ⟨by linarith, hb0.le⟩
  have hp : (((0 : ℝ), y) : ℝ × St.domain) ∈ Ioo (-T₁) b₁ ×ˢ
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ :=
    ⟨⟨by linarith, hb0⟩, hyball⟩
  have hc2 := lrsrc_stage_pointConvergesWithin St hσI (κ := id ∘ κ) hμ (X (0, y)) y
    (fun i => q (κ (ν i + N))) (hb9 (0, y) hp)
    (parabolicStageChartEDist St hσI (hκ.comp hμ) (fun i => q (κ (ν i + N))) y hlimq')
  refine ⟨(St.sub ∘ id ∘ κ) ∘ fun i => ν i + N,
    ((St.strictMono_sub.comp strictMono_id).comp hκ).comp hμ, X (0, y), fun i =>
      (St.chart (κ (ν i + N))).toSpaceTime (St.toCarrier (κ (ν i + N)) (q (κ (ν i + N))),
        ⟨_, St.times_mem (κ (ν i + N)) 0 hσI⟩), fun i => ⟨add_zero _, ?_⟩, hc2⟩
  -- at `σ₀ = 0` the stage points are the window points of the targets
  obtain ⟨⟨-, hh, heq⟩, -, hpt⟩ := hN (ν i + N) (by omega)
  have ht : (⟨_, St.times_mem (κ (ν i + N)) 0 hσI⟩ : (St.chart (κ (ν i + N))).times) =
      ⟨_, hh⟩ := Subtype.ext (add_zero _)
  have e1 : (St.chart (κ (ν i + N))).toSpaceTime (St.toCarrier (κ (ν i + N))
      (q (κ (ν i + N))), ⟨_, St.times_mem (κ (ν i + N)) 0 hσI⟩) = v (St.sub (κ (ν i + N))) := by
    rw [ht]
    exact heq
  exact (lrwst_point_congr e1).trans hpt

/-- **(17-a-i-S), proved**: `limitRowLinkSameTimeStep_of_stageCapture`. -/
theorem limitRowLinkSameTimeStep : LimitRowLinkSameTimeStepStatement.{u} E :=
  limitRowLinkSameTimeStep_of_stageCapture limitRowWindowSameTimeStageCapture

/-- **(17-a-i), proved**: `limitRowLinkSameTimeSubconverge_of_step`. -/
theorem limitRowLinkSameTimeSubconverge : LimitRowLinkSameTimeSubconvergeStatement.{u} E :=
  limitRowLinkSameTimeSubconverge_of_step limitRowLinkSameTimeStep

/-- **(17-a), proved**: `limitRowLinkSameTimeCapture_of_stageCapture`. -/
theorem limitRowLinkSameTimeCapture : LimitRowLinkSameTimeCaptureStatement.{u} E :=
  limitRowLinkSameTimeCapture_of_stageCapture limitRowWindowSameTimeStageCapture

end RicciFlow.Bamler.Structure
