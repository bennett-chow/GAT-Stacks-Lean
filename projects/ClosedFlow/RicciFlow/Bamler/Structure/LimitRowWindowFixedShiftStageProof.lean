/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowBackwardShortStepProof
import RicciFlow.Bamler.Structure.LimitRowWindowSameTimeStageCaptureProof
import RicciFlow.Bamler.Structure.LimitRowLocalChartsRadiusCaptureTools

/-! # (S⁰) the window stage capture at a fixed backward shift, proved

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202) and Claim 9.24.1(b)
(l.6232–6275). Target: `LimitRowWindowFixedShiftStageCaptureStatement E`
(`LimitRowBackwardShortStepProof.lean`, J187).

`limitRowWindowFixedShiftStageCapture` proves (S⁰) outright, following
`limitRowWindowSameTimeStageCapture` (J157) at the stage centre:

* the rows hypotheses at `zs k`, scale `ρ'/2` (`selbr_window_rows_thm924`), and Theorem 9.24
  (`thm924`) at `z`: `z` is regular, `P°(z; ρ'/2, -(ρ'/2)², T*) ⊆ ℛ*` is unscathed,
  `0 < T* ≤ (ρ'/2)²`;
* a parabolic stage on `(-T₁, b₁)`, `T₁ = ρ'²/8`, `b₁ = T*/2`, capture radius `r₁ = 3ρ'/8`
  (`exists_parabolicStage`), and Claim 9.24.1 (a), (b) on it (`ParabolicStage.claim9241_ab`);
* Claim 9.24.1(b) at `(s₀, x′)` (`x′` the stage centre; `-T₁ < -ρ'²/16 ≤ s₀ ≤ 0 < b₁`) gives the
  convergence of the stage points `ψₖ(x′, s₀)` to `y = χ(s₀, x′)`;
* the stage charts are static on `t(zs (sub k)) + (-T₁, b₁)`
  (`LimitRow.windowRegularChart_slice_eq_of_mem`) and `ψₖ(x′, 0) = zs (sub k)`
  (`ParabolicStage.center_eq`), so `ψₖ(x′, s₀)` has the manifold point of `zs (sub k)`;
* `y ∈ χ((-T₁, b₁) × B(x′, r₁)) = P°(z; r₁, -T₁, b₁) ⊆ P°(z; ρ'/2, -(ρ'/2)², T*) ⊆ ℛ*`.

Corollaries over (V) `LimitRowWindowVaryingOffsetStatement` alone: (17-b-i-S), Gen leaf 17
`centredLimitWindowLinkStepCaptureGen` and `n = 4` leaf 17 `centredLimitWindowLinkStepCapture`
(through the J187 `_of_stepChildren` closers).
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
private theorem lrwfs_point_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {M : ℕ} {a₀ : ℝ} {k : ℕ} {w₁ w₂ : (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime}
    (h : w₁ = w₂) :
    (show (Z (φ (σ (k + M)))).M from w₁.point.val) =
      (show (Z (φ (σ (k + M)))).M from w₂.point.val) := by
  subst h
  rfl

/-- **(S⁰), proved** (see the module docstring). -/
theorem limitRowWindowFixedShiftStageCapture :
    LimitRowWindowFixedShiftStageCaptureStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ σ hσ a₀ M hlt hS hIn ρ' e hρ' hρ1 hne z zs hlo hhi hconv hrad s₀ hs₀
  have hρsq : 0 < ρ' ^ 2 := by positivity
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
  obtain ⟨κ, hκ, X, -, -, himage, -, hb9, -⟩ := ParabolicStage.claim9241_ab hS hconv St
    strictMono_id h hr₁0 hT₁0 hb0 le_rfl le_rfl le_rfl
    ⟨a₀ + ρ' ^ 2 / 2, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    ⟨(z.time : ℝ) + Tstar, ⟨mem_Iic.2 (by linarith), by linarith, by linarith⟩, by linarith⟩
    hU₁ (hinc.trans hsub)
  -- Claim 9.24.1(b) at `(s₀, x′)`
  have hs₀' : s₀ ∈ Ioo (-T₁) b₁ := ⟨by rw [hT₁]; linarith [hs₀.1], hs₀.2.trans_lt hb0⟩
  have hσI : s₀ ∈ Icc (-T₁) b₁ := Ioo_subset_Icc_self hs₀'
  have hcen : (⟨St.center, St.center_mem⟩ : St.domain) ∈
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ := by
    change riemannianEDistOf _ _ _ < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hr₁0
  have hp : ((s₀, ⟨St.center, St.center_mem⟩) : ℝ × St.domain) ∈ Ioo (-T₁) b₁ ×ˢ
      riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r₁ :=
    ⟨hs₀', hcen⟩
  have hc := hb9 _ hp (fun k => (St.chart (κ k)).toSpaceTime
    (St.toCarrier (κ k) ⟨St.center, St.center_mem⟩, ⟨_, St.times_mem (κ k) s₀ hσI⟩))
    fun _ _ => rfl
  refine ⟨St.sub ∘ id ∘ κ, (St.strictMono_sub.comp strictMono_id).comp hκ,
    X (s₀, ⟨St.center, St.center_mem⟩), fun i => (St.chart (κ i)).toSpaceTime
      (St.toCarrier (κ i) ⟨St.center, St.center_mem⟩, ⟨_, St.times_mem (κ i) s₀ hσI⟩),
    fun i => ⟨rfl, ?_⟩, hc, hsub (hinc (himage.subset (mem_image_of_mem X hp)))⟩
  -- the stage charts are static, and `ψₖ(x′, 0) = zs (sub k)`
  set k := κ i with hk
  have h0 : ((zs (St.sub k)).time : ℝ) ∈ (St.chart k).times := by
    simpa only [add_zero] using St.times_mem k 0 ⟨by linarith, hb0.le⟩
  have hO : Ioo (((zs (St.sub k)).time : ℝ) + -T₁) (((zs (St.sub k)).time : ℝ) + b₁) ⊆
      (St.chart k).times := fun t ht => by
    have h' := St.times_mem k (t - ((zs (St.sub k)).time : ℝ))
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at h'
  have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (σ (St.sub k + M)))) a₀
    (hlt (St.sub k)) (St.chart k) (hS.hConcentrated (some (St.sub k))) isOpen_Ioo
    ordConnected_Ioo hO (St.toCarrier k ⟨St.center, St.center_mem⟩)
    (t₁ := ((zs (St.sub k)).time : ℝ) + s₀) (t₂ := ((zs (St.sub k)).time : ℝ))
    ⟨by linarith [hs₀'.1], by linarith [hs₀'.2]⟩ ⟨by linarith, by linarith⟩
  exact hst.trans (lrwfs_point_congr (St.center_eq k h0))

/-! ## (V) the varying offsets at a limit point of `ℛ*` -/

/-- **(V), proved** (the route of the docstring of `LimitRowWindowVaryingOffsetStatement`):
`exists_atlas_point` along `ν`, `K.converges_iff` forward along `id`, the static stage charts on
an interval `(l, u')` about `t` inside `K.lim.times`, and `K.converges_iff` backward along the
tail `· + N`. -/
theorem limitRowWindowVaryingOffset : LimitRowWindowVaryingOffsetStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ σ hσ a₀ M hlt hS hIn ν hν y ys hy hyc e he
  have hyt : (y.time : ℝ) ∈ Ioo a₀ 0 := y.time.2.1.2
  have hytop : ∃ s' ∈ (Iic (0 : ℝ) ∩ Ioo a₀ 0), (y.time : ℝ) < s' :=
    ⟨(y.time : ℝ) / 2, ⟨mem_Iic.2 (by linarith [hyt.2]), by linarith [hyt.1, hyt.2],
      by linarith [hyt.2]⟩, by linarith [hyt.2]⟩
  obtain ⟨ns, hns, hatlas⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' hν
  obtain ⟨K, p, t, hpt, hint⟩ := hatlas y hy hytop
  subst hpt
  -- the convergence along `ν ∘ ns`, then through `id`, in `K`-chart coordinates
  have hc' := pointConvergesWithin_reindex_comp (P := lrwcP Z φ R σ M a₀) hns hyc
  have hc'' := (pointConvergesWithin_reindex_map_map_iff (σ := ν ∘ ns) (κ := id)
    (P := lrwcP Z φ R σ M a₀) (C := lrwcC Z φ R C σ M a₀)
    (K.lim.toSpaceTime (p, t)) (fun k => ys (ns k))).2 hc'
  obtain ⟨q, hq, hqt⟩ := (K.converges_iff id strictMono_id p t _).1 hc''
  have hlimt : K.lim.times ∈ 𝓝 (t : ℝ) := mem_interior_iff_mem_nhds.1 hint
  obtain ⟨l, u', ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hlimt
  have hq1 : Tendsto (fun k => (q k).1) atTop (𝓝 p) := (continuous_fst.tendsto _).comp hqt
  have hq2 : Tendsto (fun k => (q k).2) atTop (𝓝 (t : ℝ)) :=
    (continuous_snd.tendsto _).comp hqt
  have he' : Tendsto (fun k => e (ns k)) atTop (𝓝 0) := he.comp hns.tendsto_atTop
  have hq2e : Tendsto (fun k => (q k).2 + e (ns k)) atTop (𝓝 (t : ℝ)) := by
    simpa only [add_zero] using hq2.add he'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.and (K.eventually_embedding.and
    ((hq2.eventually (Ioo_mem_nhds hl hu)).and (hq2e.eventually (Ioo_mem_nhds hl hu)))))
  have hmem : ∀ i, (q (i + N)).2 + e (ns (i + N)) ∈ (K.chart (i + N)).times := fun i =>
    (hN (i + N) (Nat.le_add_left N i)).2.1.1 (hlu (hN (i + N) (Nat.le_add_left N i)).2.2.2)
  have hκ : StrictMono fun i : ℕ => i + N := fun i j h => Nat.add_lt_add_right h N
  have hκT : Tendsto (fun i : ℕ => i + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨fun i => ns (i + N), hns.comp hκ, fun i => (K.chart (i + N)).toSpaceTime
    (K.toCarrier (i + N) (q (i + N)).1, ⟨_, hmem i⟩), fun i => ?_, ?_⟩
  · obtain ⟨⟨hkt, -, hkeq⟩, hemb, hI1, hI2⟩ := hN (i + N) (Nat.le_add_left N i)
    have hkeq' : (K.chart (i + N)).toSpaceTime (K.toCarrier (i + N) (q (i + N)).1,
        ⟨(q (i + N)).2, hkt⟩) = ys (ns (i + N)) := hkeq
    have hO : Ioo l u' ⊆ (K.chart (i + N)).times := hlu.trans hemb.1
    refine ⟨?_, ?_⟩
    · have h1 : ((ys (ns (i + N))).time : ℝ) = (q (i + N)).2 := by
        rw [← hkeq']
        rfl
      change (q (i + N)).2 + e (ns (i + N)) = ((ys (ns (i + N))).time : ℝ) + e (ns (i + N))
      rw [h1]
    · have hst := LimitRow.windowRegularChart_slice_eq_of_mem (Z (φ (σ (ν (ns (i + N)) + M))))
        a₀ (hlt (ν (ns (i + N)))) (K.chart (i + N)) (hS.hConcentrated (some (ν (ns (i + N)))))
        isOpen_Ioo ordConnected_Ioo hO (K.toCarrier (i + N) (q (i + N)).1) hI2 hI1
      exact hst.trans (lrwfs_point_congr hkeq')
  · -- back through `K.converges_iff` along the tail `· + N`
    have hc3 := (K.converges_iff (fun i => i + N) hκ p t (fun i => (K.chart (i + N)).toSpaceTime
      (K.toCarrier (i + N) (q (i + N)).1, ⟨_, hmem i⟩))).2
      ⟨fun i => ((q (i + N)).1, (q (i + N)).2 + e (ns (i + N))), Eventually.of_forall fun i =>
        ⟨hmem i, hlu (hN (i + N) (Nat.le_add_left N i)).2.2.2, rfl⟩,
        (hq1.comp hκT).prodMk_nhds (hq2e.comp hκT)⟩
    exact pointConvergesWithin_reindex_map_map (σ := ν ∘ ns) (κ := fun i => i + N)
      (P := lrwcP Z φ R σ M a₀) (C := lrwcC Z φ R C σ M a₀) _ _ hc3

/-! ## Corollaries over (V) alone -/

/-- **(S⁻) over (V) alone.** -/
theorem limitRowWindowBackwardShiftStageCapture_of_varyingOffset
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    LimitRowWindowBackwardShiftStageCaptureStatement.{u} E :=
  limitRowWindowBackwardShiftStageCapture_of_children limitRowWindowFixedShiftStageCapture hV

/-- **(17-b-i-S) over (V) alone.** -/
theorem limitRowBackwardShortStep_of_varyingOffset
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    LimitRowBackwardShortStepStatement.{u} E :=
  limitRowBackwardShortStep_of_stepChildren limitRowWindowFixedShiftStageCapture hV

/-- **Gen leaf 17 over (V) alone**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_varyingOffset
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_stepChildren limitRowWindowFixedShiftStageCapture hV n

/-- **S1 leaf 17 (`n = 4`) over (V) alone.** -/
theorem centredLimitWindowLinkStepCapture_of_varyingOffset
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_stepChildren limitRowWindowFixedShiftStageCapture hV

/-! ## Unconditional corollaries -/

/-- **(S⁻), proved.** -/
theorem limitRowWindowBackwardShiftStageCapture :
    LimitRowWindowBackwardShiftStageCaptureStatement.{u} E :=
  limitRowWindowBackwardShiftStageCapture_of_varyingOffset limitRowWindowVaryingOffset

/-- **(17-b-i-S), proved.** -/
theorem limitRowBackwardShortStep : LimitRowBackwardShortStepStatement.{u} E :=
  limitRowBackwardShortStep_of_varyingOffset limitRowWindowVaryingOffset

/-- **(17-b-i), proved.** -/
theorem limitRowLinkBackwardShiftSubconverge :
    LimitRowLinkBackwardShiftSubconvergeStatement.{u} E :=
  limitRowLinkBackwardShiftSubconverge_of_shortStep limitRowBackwardShortStep

/-- **(17-b), proved.** -/
theorem limitRowLinkBackwardShift : LimitRowLinkBackwardShiftStatement.{u} E :=
  limitRowLinkBackwardShift_of_shortStep limitRowBackwardShortStep

/-- **(17-L), proved.** -/
theorem limitRowLinkStepCapture : LimitRowLinkStepCaptureStatement.{u} E :=
  limitRowLinkStepCapture_of_shortStep limitRowBackwardShortStep

/-- **Gen leaf 17, proved**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_shortStep limitRowBackwardShortStep n

/-- **S1 leaf 17 (`n = 4`), proved.** -/
theorem centredLimitWindowLinkStepCapture : CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_shortStep limitRowBackwardShortStep

end RicciFlow.Bamler.Structure
