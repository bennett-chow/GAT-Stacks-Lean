/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowLinkBackwardShiftSubconvergeProof
import RicciFlow.Bamler.Structure.LimitRowLinkSameTimeStepProof

/-! # (17-b-i-S) one short backward step, over a window stage capture with a backward shift

Bamler II, arXiv:2008.09298v2, Theorem 9.24 (`Thm_conv_parab_nbhd`, l.6202) and Claim 9.24.1(b)
(l.6232–6275); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target:
`LimitRowBackwardShortStepStatement E` (`LimitRowLinkBackwardShiftSubconvergeProof.lean`, J181).

`limitRowBackwardShortStep_of_stageShift` (proved here) closes (17-b-i-S) with `δ = 1/(64 n²)`
over one window-level child, exactly as `limitRowLinkSameTimeStep_of_children` (J140) closes
(17-a-i-S) over (W) and (S); (W) is `limitRowSameTimeWindowTransfer`:

* (S⁻) `LimitRowWindowBackwardShiftStageCaptureStatement`: on a window `Setting` of a far tail
  `M` of `φ ∘ σ`, anchors `zₖ → z` within the window correspondence with `r_Rm(zₖ) > e ≥ n ρ'`
  and `a₀ + ρ'² < t(z) < -ρ'²`; offsets `dₖ ∈ [-ρ'²/16, 0]` with `dₖ → s₀`. Then along a
  subsequence the window points at the anchors' own manifold points and the times
  `t(zₖ) + dₖ` converge within the window correspondence.

The glue takes the window `(-2, 0)` (anchor times in `[-15/16, -1/2]`), `ρ' = ρ₁/(2n)`,
`e = ρ₁/2 < ρ₁ ≤ r_Rm(bₖ, T + wₖ)` and `dₖ = w'ₖ - wₖ ∈ [-δ ρ₁², 0] = [-ρ'²/16, 0]`.

Corollaries over (S⁻) alone: (17-b-i-S), Gen leaf 17 `centredLimitWindowLinkStepCaptureGen` and
`n = 4` leaf 17 `centredLimitWindowLinkStepCapture` (through the J181 `_of_shortStep` closers).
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
/-- **Child (S⁻): the window stage capture at a short backward shift of the anchors** (Bamler II
Theorem 9.24 and Claim 9.24.1(b), l.6232–6275). On a window `Setting` of the tail `M` of
`φ ∘ σ`, let window points `zs k → z` within the window correspondence, `0 < ρ'`, `ρ'² ≤ 1`,
`n ρ' ≤ e`, `a₀ + ρ'² < t(z) < -ρ'²`, and eventually `r_Rm(zs k) > e` (`selbrRowRadius`). Let
`d k ∈ [-ρ'²/16, 0]` with `d k → s₀`. Then along a subsequence `ν` the window points at the
times `t(zs (ν i)) + d (ν i)` and at the manifold points of `zs (ν i)` converge within the
window correspondence.

*Why true.* As in `limitRowWindowSameTimeStageCapture` (J157): `selbr_window_rows_thm924`
(scale `ρ'/2`), `thm924` at `z`, a parabolic stage on `(-ρ'²/8, T*/2)` about `zs`
(`exists_parabolicStage`) and Claim 9.24.1 (a), (b) on it (`ParabolicStage.claim9241_ab`).
Since `|s₀| ≤ ρ'²/16 < ρ'²/8`, Claim 9.24.1(b) at `(s₀, x′)` (`x′` the stage centre) gives the
convergence of the stage points `ψₖ(x′, s₀)`, which are the anchors' manifold points at the
times `t(zs k) + s₀` (static stage charts, `LimitRow.windowRegularChart_slice_eq_of_mem`), to
`w = χ(s₀, x′) ∈ P°(z; ρ'/2, …) ⊆ ℛ*`. The varying offsets: along a further subsequence an atlas
member `K` of Theorem 9.21 contains `w` at an interior chart time
(`ParabolicStage.exists_atlas_point`);
`K.converges_iff` writes the points at `t(zs k) + s₀` as `K`-chart points `(pₖ, tₖ) → (p, t(w))`;
the `K` stage charts of a row are static, so the points at `t(zs k) + d k` are the chart points
`(pₖ, tₖ + d k - s₀) → (p, t(w))`, and `K.converges_iff` backwards gives their convergence to
`w`. -/
def LimitRowWindowBackwardShiftStageCaptureStatement : Prop :=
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
    ∀ (d : ℕ → ℝ) (s₀ : ℝ), (∀ k, d k ∈ Icc (-(ρ' ^ 2 / 16)) 0) →
      Tendsto d atTop (𝓝 s₀) →
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (y : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (ys : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν i))).flow.SpaceTime),
      (∀ i, ((ys i).time : ℝ) = ((zs (ν i)).time : ℝ) + d (ν i) ∧
        (show (Z (φ (σ (ν i + M)))).M from (ys i).point.val) =
          (show (Z (φ (σ (ν i + M)))).M from (zs (ν i)).point.val)) ∧
      ((lrwcC Z φ R C σ M a₀).reindex (Option.map ν)).PointConvergesWithin
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).time)
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).point)
        (∅ ∩ Ioo a₀ 0)

/-! ## (S⁻) over a fixed shift (S⁰) and the varying offsets (V) -/

variable (E) in
/-- **Child (S⁰): the window stage capture at a fixed backward shift `s₀` of the anchors.** The
binders of (S⁻) with one offset `s₀ ∈ [-ρ'²/16, 0]`: along a subsequence `ν` the window points
at the times `t(zs (ν i)) + s₀` and the manifold points of `zs (ν i)` converge within the window
correspondence to a point `y` of `ℛ*` (`smoothSet`).

*Why true.* `limitRowWindowSameTimeStageCapture` (J157) at the stage centre with `σ₀ = s₀`
instead of `0`: `selbr_window_rows_thm924`, `thm924`, the stage on `(-T₁, T*/2)`,
`T₁ = ρ'²/8 > ρ'²/16 ≥ -s₀` (`exists_parabolicStage`), `ParabolicStage.claim9241_ab`; Claim
9.24.1(b) at `(s₀, x′)` gives the convergence of `ψₖ(x′, s₀)`; the stage charts are static
(`LimitRow.windowRegularChart_slice_eq_of_mem`, as in the template
`limitRowRegularScaleWindowStageRowCaptureNbhd'_of_children`) and `ψₖ(x′, 0) = zs (sub k)`, so
`ψₖ(x′, s₀)` has the manifold point of `zs (sub k)`; `y = χ(s₀, x′) ∈ P°(z; 3ρ'/8, …) ⊆ ℛ*`
(`himage`, `hsub` of `thm924`, as the template's last clause). No ball capture is needed. -/
def LimitRowWindowFixedShiftStageCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a₀ : ℝ) (M : ℕ),
      (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
    ∀ (hS : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
        (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial),
    ∀ (ρ' e : ℝ), 0 < ρ' → ρ' ^ 2 ≤ 1 → (Module.finrank ℝ E : ℝ) * ρ' ≤ e →
    ∀ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
      a₀ + ρ' ^ 2 < (z.time : ℝ) → (z.time : ℝ) < -ρ' ^ 2 →
      (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
        (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) →
      (∀ᶠ k in atTop, ENNReal.ofReal e <
        selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ)) →
    ∀ s₀ : ℝ, s₀ ∈ Icc (-(ρ' ^ 2 / 16)) 0 →
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (y : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (ys : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν i))).flow.SpaceTime),
      (∀ i, ((ys i).time : ℝ) = ((zs (ν i)).time : ℝ) + s₀ ∧
        (show (Z (φ (σ (ν i + M)))).M from (ys i).point.val) =
          (show (Z (φ (σ (ν i + M)))).M from (zs (ν i)).point.val)) ∧
      ((lrwcC Z φ R C σ M a₀).reindex (Option.map ν)).PointConvergesWithin
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).time)
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).point)
        (∅ ∩ Ioo a₀ 0) ∧
      y ∈ smoothSet (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0) hS.ordConnected_times hIn
        hS.regularPartsCompatible'

variable (E) in
/-- **Child (V): varying time offsets at a limit point of `ℛ*`.** On a window `Setting` of the
tail `M` of `φ ∘ σ`, let window points `ys i` (along `ν`) converge within the window
correspondence to `y ∈ ℛ*`, and let `e i → 0`. Then along a further subsequence `μ` the window
points at the same manifold points and the times `t(ys (μ i)) + e (μ i)` converge to `y`.

*Why true.* `SmoothConvergence.exists_atlas_point` along `ν` gives a further subsequence and an
atlas member `K` (Theorem 9.21) with `y = K.lim(p, t)`, `t ∈ interior K.lim.times`
(`y.time < 0 ∈ I^∞`-bound from the window). `K.converges_iff` (forward) writes `ys` as `K`-chart
points `(pᵢ, tᵢ) → (p, t)`; the `K` stage charts of a row are static
(`LimitRow.windowRegularChart_slice_eq_of_mem` on a small interval about `t` inside
`interior K.lim.times ⊆ (K.chart i).times`), so the chart points `(pᵢ, tᵢ + e i) → (p, t)` are
window points at the manifold points of `ys` and the shifted times, and `K.converges_iff`
(backward) gives their convergence to `y`. -/
def LimitRowWindowVaryingOffsetStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (a₀ : ℝ) (M : ℕ),
      (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
    ∀ (hS : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
        (bamlerHn (Module.finrank ℝ E)))
      (hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial),
    ∀ ν : ℕ → ℕ, StrictMono ν → ∀ (y : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
      (ys : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν i))).flow.SpaceTime),
      y ∈ smoothSet (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0) hS.ordConnected_times hIn
        hS.regularPartsCompatible' →
      ((lrwcC Z φ R C σ M a₀).reindex (Option.map ν)).PointConvergesWithin
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).time)
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map ν)) y ys o).point)
        (∅ ∩ Ioo a₀ 0) →
    ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
    ∃ μ : ℕ → ℕ, StrictMono μ ∧
      ∃ ys' : ∀ i, (lrwcP Z φ R σ M a₀ (some (ν (μ i)))).flow.SpaceTime,
      (∀ i, ((ys' i).time : ℝ) = ((ys (μ i)).time : ℝ) + e (μ i) ∧
        (show (Z (φ (σ (ν (μ i) + M)))).M from (ys' i).point.val) =
          (show (Z (φ (σ (ν (μ i) + M)))).M from (ys (μ i)).point.val)) ∧
      ((lrwcC Z φ R C σ M a₀).reindex (Option.map (ν ∘ μ))).PointConvergesWithin
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map (ν ∘ μ))) y ys' o).time)
        (fun o => (extend (P := fun o => lrwcP Z φ R σ M a₀ (o.map (ν ∘ μ))) y ys' o).point)
        (∅ ∩ Ioo a₀ 0)

/-- **(S⁻) over (S⁰) and (V)**: (S⁰) at `s₀ = lim dₖ`, then (V) with `eᵢ = d (ν i) - s₀`. -/
theorem limitRowWindowBackwardShiftStageCapture_of_children
    (h0 : LimitRowWindowFixedShiftStageCaptureStatement.{u} E)
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    LimitRowWindowBackwardShiftStageCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hlim σ hσ a₀ M hlt hS ρ' e hρ' hρ1 hne z zs hlo hhi hzc hrad d s₀
    hdI hdT
  have ha₀ : a₀ < 0 := by nlinarith
  have hIn : ∀ o, (lrwcP Z φ R σ M a₀ o).times.Nontrivial := limitRowWindow_nontrivial ha₀ hlt hS
  have hs₀I : s₀ ∈ Icc (-(ρ' ^ 2 / 16)) 0 :=
    isClosed_Icc.mem_of_tendsto hdT (Eventually.of_forall hdI)
  obtain ⟨ν, hν, y, ys, hys, hyc, hysm⟩ := h0 Y Z htol φ R C hlim σ hσ a₀ M hlt hS hIn ρ' e
    hρ' hρ1 hne z zs hlo hhi hzc hrad s₀ hs₀I
  have he : Tendsto (fun i => d (ν i) - s₀) atTop (𝓝 0) := by
    have h := (hdT.comp hν.tendsto_atTop).sub_const s₀
    rwa [sub_self] at h
  obtain ⟨μ, hμ, ys', hys', hyc'⟩ := hV Y Z htol φ R C hlim σ hσ a₀ M hlt hS hIn ν hν y ys
    hysm hyc (fun i => d (ν i) - s₀) he
  refine ⟨ν ∘ μ, hν.comp hμ, y, ys', fun i => ⟨?_, (hys' i).2.trans (hys (μ i)).2⟩, hyc'⟩
  rw [(hys' i).1, (hys (μ i)).1]
  simp only [Function.comp]
  ring

/-! ## The step over the child -/

/-- **(17-b-i-S) over (S⁻)**, with `δ = 1/(64 n²)` (see the module docstring). -/
theorem limitRowBackwardShortStep_of_stageShift
    (hC : LimitRowWindowBackwardShiftStageCaptureStatement.{u} E) :
    LimitRowBackwardShortStepStatement.{u} E := by
  intro _
  have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
  refine ⟨1 / (64 * (Module.finrank ℝ E : ℝ) ^ 2), by positivity, ?_⟩
  intro Y Z htol φ R C hlim σ hσ b w yinf hw hconv ρ₁ hρ₁ hρ₁1 hfl w' hw' s₀ hs₀
  -- the limit time lies in `[-15/16, -1/2]`
  have htime : Tendsto w atTop (𝓝 (yinf.time : ℝ)) := by
    obtain ⟨xs, hxs, hc⟩ := hconv
    exact hc.1.congr fun n => (hxs n).1
  have hyI : (yinf.time : ℝ) ∈ Icc (-15 / 16 : ℝ) (-1 / 2) :=
    isClosed_Icc.mem_of_tendsto htime (Eventually.of_forall hw)
  -- the window `(-2, 0)` of a far tail
  obtain ⟨M, hlt, hS, ⟨z, zs, hzt, hzs, hzc⟩, hback⟩ :=
    limitRowSameTimeWindowTransfer Y Z htol φ R C hlim σ hσ b w yinf
    (-2) (fun k => ⟨by linarith [(hw k).1], by linarith [(hw k).2]⟩)
    ⟨by linarith [hyI.1], by linarith [hyI.2]⟩ hconv
  -- the scale `ρ' = ρ₁/(2n)` and the threshold `e = ρ₁/2`
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = ρ₁ / (2 * (Module.finrank ℝ E : ℝ)) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
  have hρ'h : ρ' ≤ 1 / 2 := by
    rw [hρ', div_le_iff₀ (by positivity)]
    nlinarith
  have hρ'sq : ρ' ^ 2 ≤ 1 / 4 := by nlinarith
  have hne : (Module.finrank ℝ E : ℝ) * ρ' ≤ ρ₁ / 2 := by
    refine le_of_eq ?_
    rw [hρ', mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hδ : 1 / (64 * (Module.finrank ℝ E : ℝ) ^ 2) * ρ₁ ^ 2 = ρ' ^ 2 / 16 := by
    rw [hρ']
    field_simp
    ring
  have hrad : ∀ᶠ k in atTop, ENNReal.ofReal (ρ₁ / 2) <
      selbrRowRadius Z ((φ ∘ σ) (k + M)) (zs k).point.val ((zs k).time : ℝ) := by
    filter_upwards [(tendsto_add_atTop_nat M).eventually hfl] with k hk
    obtain ⟨h1, h2⟩ := hzs k
    change ENNReal.ofReal (ρ₁ / 2) < curvatureRadius (Z (φ (σ (k + M)))).S
      (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
      ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ))
    rw [h2, h1]
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ₁).2 (by linarith)).trans_le hk
  -- the offsets `d k = w' (k + M) - w (k + M) ∈ [-ρ'²/16, 0]`
  have hdI : ∀ k, w' (k + M) - w (k + M) ∈ Icc (-(ρ' ^ 2 / 16)) 0 := by
    intro k
    have h := hw' (k + M)
    rw [hδ] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hdT : Tendsto (fun k => w' (k + M) - w (k + M)) atTop (𝓝 s₀) :=
    hs₀.comp (tendsto_add_atTop_nat M)
  -- the window stage capture at the shifted times, and back to convergence within `C`
  obtain ⟨ν, hν, y, ys, hys, hyc⟩ := hC Y Z htol φ R C hlim σ hσ (-2) M hlt hS ρ' (ρ₁ / 2)
    hρ'0 (by linarith) hne z zs (by rw [hzt]; linarith [hyI.1])
    (by rw [hzt]; linarith [hyI.2]) hzc hrad (fun k => w' (k + M) - w (k + M)) s₀ hdI hdT
  obtain ⟨y', hy'⟩ := hback ν hν (fun i => w' (ν i + M)) (fun i => b (ν i + M)) y ys
    (fun i => ⟨by rw [(hys i).1, (hzs (ν i)).1]; ring, (hys i).2.trans (hzs (ν i)).2⟩) hyc
  exact ⟨fun i => ν i + M, fun i j h => Nat.add_lt_add_right (hν h) M, y', hy'⟩

/-! ## Corollaries over (S⁻) alone -/

/-- **(17-b-i) over (S⁻) alone.** -/
theorem limitRowLinkBackwardShiftSubconverge_of_stageShift
    (hC : LimitRowWindowBackwardShiftStageCaptureStatement.{u} E) :
    LimitRowLinkBackwardShiftSubconvergeStatement.{u} E :=
  limitRowLinkBackwardShiftSubconverge_of_shortStep (limitRowBackwardShortStep_of_stageShift hC)

/-- **(17-L) over (S⁻) alone.** -/
theorem limitRowLinkStepCapture_of_stageShift
    (hC : LimitRowWindowBackwardShiftStageCaptureStatement.{u} E) :
    LimitRowLinkStepCaptureStatement.{u} E :=
  limitRowLinkStepCapture_of_shortStep (limitRowBackwardShortStep_of_stageShift hC)

/-- **Gen leaf 17 over (S⁻) alone**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_stageShift
    (hC : LimitRowWindowBackwardShiftStageCaptureStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_shortStep (limitRowBackwardShortStep_of_stageShift hC) n

/-- **S1 leaf 17 (`n = 4`) over (S⁻) alone.** -/
theorem centredLimitWindowLinkStepCapture_of_stageShift
    (hC : LimitRowWindowBackwardShiftStageCaptureStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_shortStep (limitRowBackwardShortStep_of_stageShift hC)

/-! ## Corollaries over (S⁰) and (V) -/

/-- **(17-b-i-S) over (S⁰) and (V).** -/
theorem limitRowBackwardShortStep_of_stepChildren
    (h0 : LimitRowWindowFixedShiftStageCaptureStatement.{u} E)
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    LimitRowBackwardShortStepStatement.{u} E :=
  limitRowBackwardShortStep_of_stageShift
    (limitRowWindowBackwardShiftStageCapture_of_children h0 hV)

/-- **Gen leaf 17 over (S⁰) and (V)**, every `n`. -/
theorem centredLimitWindowLinkStepCaptureGen_of_stepChildren
    (h0 : LimitRowWindowFixedShiftStageCaptureStatement.{u} E)
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) (n : ℕ) :
    CentredLimitWindowLinkStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkStepCaptureGen_of_shortStep
    (limitRowBackwardShortStep_of_stepChildren h0 hV) n

/-- **S1 leaf 17 (`n = 4`) over (S⁰) and (V).** -/
theorem centredLimitWindowLinkStepCapture_of_stepChildren
    (h0 : LimitRowWindowFixedShiftStageCaptureStatement.{u} E)
    (hV : LimitRowWindowVaryingOffsetStatement.{u} E) :
    CentredLimitWindowLinkStepCaptureStatement.{u} E :=
  centredLimitWindowLinkStepCapture_of_shortStep (limitRowBackwardShortStep_of_stepChildren h0 hV)

end RicciFlow.Bamler.Structure
