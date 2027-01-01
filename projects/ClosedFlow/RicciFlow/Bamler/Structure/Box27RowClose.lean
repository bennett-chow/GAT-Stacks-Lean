/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27Diagonal
import RicciFlow.Bamler.Structure.Box27RowCloseConverge
import RicciFlow.Bamler.Structure.Box27RowClosePad

/-! # Change of basepoints at a fixed scale, over the row-rescaling identification

Bamler II, arXiv:2003.07708v2, `synthflow31-arxiv-2.tex`, l.4147–4156. The child
`Box27DiagonalRowCloseStatement` (`Box27Diagonal.lean`) is closed here by
`box27DiagonalRowClose_of_children` over one statement-only child:

* `Box27RowRescaleIdentStatement` (**the rescaled row is the rescaled pair of the past**): on
  every window, the support pair of the `λ`-rescaled row about `(x_j, t_j)` has the same intrinsic
  distance to every pair as the `λ`-rescaling about `t_j` of the pair of the past of `x_j`.

Proved ingredients:
* `box27RowClose_tendsto_fDistance_pointedPast` (`Box27RowCloseConverge.lean`): the pairs of the
  past of the given points `x_j → x` converge on every window `[α, t]` of the limit domain;
* `fDistance_restrict_le_add_of_subset` (`Box27RowClosePad.lean`): enlarging a window by a time
  set of measure `≤ δ²` raises `d_𝔽` by at most `δ`, which gives uniformity over the subwindows
  reaching towards `-T_∞` when `T_∞ < ∞`;
* `fDistance_restrict_le_of_subset` (shrinking windows) and `fDistance_parabolicRescale`
  (`d_𝔽` scales by `λ`), combined in `box27RowClose_shiftRescale_le`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

universe u

namespace RicciFlow.Bamler.Structure

/-- **Child: the rescaled row is the rescaled pair of the past** (Bamler II, l.4124–4128 and
l.4147–4156). On every window `W` of both time domains, the support pair of the `λ`-rescaled row
about `X_j = (x_j, t_j)` (metrics `λ² g_{j, t_j + s/λ²}`, kernel flow of `(x_j, 0)`) has the same
intrinsic distance to every pair `Q` over `W` as the `λ`-rescaling about `t_j` of the pair of the
past of `x_j` in the `j`-th pair of the setting.

*Why true.* Both pairs have the actual times `W`. At `s ∈ W` the slice of the first is the support
of `ν_{x_j, 0; s}` in `(M_j, λ d_{g_{j, t_j + s/λ²}})`; the slice of the second is the support of
`ν_{x_j, t_j; t_j + s/λ²}` inside the support of `μ_{j, t_j + s/λ²}` in `(M_j, d_{g_{j,·}})`, with
distances multiplied by `λ`. The heat kernel of a Ricci flow on a closed manifold is positive, so
all these supports are `M_j`, and `μ_{j,·}` (a conjugate heat flow) has full support. The identity
of `M_j` is an isometry of the slices; it carries `c^{-n/2} K_j(·, t_j; ·, t_j + s/c) dg'` with
`c = λ²` and `dg' = c^{n/2} dg` to `K_j(·, t_j; ·, t_j + s/c) dg`, so the kernels and the
distinguished measures agree. An almost-always pair isometry preserves `d_𝔽` with `J = ∅`
(`AEIsometry.fDistance_eq_left`). -/
def Box27RowRescaleIdentStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (j : ℕ) (c : ℝ≥0) [NeZero c] (d : ℝ) (hd : 0 < d)
    (hdT : ENNReal.ofReal (d - (X (some j)).time) ≤ L.toSmoothSeq.T j) (W : Set ℝ)
    (hW : W ⊆ limitTimes (L.rowAt X j c d hd hdT).T)
    (hW' : W ⊆ parabolicTimes (limitTimes (L.toSmoothSeq.T j) ∩ Iic ((X (some j)).time : ℝ)) c
      (-((c : ℝ) ^ 2 * (X (some j)).time)))
    (Q : MetricFlowPair.{0} W),
    fDistance ((L.rowAt X j c d hd hdT).pair.restrict hW) Q ∅ =
      fDistance ((((pairFamily L.toSmoothSeq Tinf L.limit (some j)).pointedPast
        (X (some j)).time (X (some j)).point).shiftRescale (X (some j)).time c).restrict hW') Q ∅

/-- Shrinking to a window `W` of the rescaled window `D`, then undoing the rescaling: the
intrinsic distance of the rescaled pairs on `W` is at most `λ` times that of the pairs on `D`. -/
theorem box27RowClose_shiftRescale_le {I₁ I₂ D W : Set ℝ} (Pr : MetricFlowPair.{u} I₁)
    (Pl : MetricFlowPair.{u} I₂) (T₁ T₂ : ℝ) (hT : T₁ = T₂) (c : ℝ≥0) [NeZero c]
    (hD₁ : D ⊆ I₁) (hD₂ : D ⊆ I₂) (hWD : W ⊆ parabolicTimes D c (-((c : ℝ) ^ 2 * T₂)))
    (hW : MeasurableSet W) (hW₁ : W ⊆ parabolicTimes I₁ c (-((c : ℝ) ^ 2 * T₁)))
    (hW₂ : W ⊆ parabolicTimes I₂ c (-((c : ℝ) ^ 2 * T₂))) :
    fDistance ((Pr.shiftRescale T₁ c).restrict hW₁) ((Pl.shiftRescale T₂ c).restrict hW₂) ∅ ≤
      c * fDistance (Pr.restrict hD₁) (Pl.restrict hD₂) ∅ := by
  subst hT
  have h := fDistance_restrict_le_of_subset (Pr.shiftRescale T₁ c) (Pl.shiftRescale T₁ c)
    (parabolicTimes_mono hD₁) (parabolicTimes_mono hD₂) hWD hW ∅
  rw [empty_inter] at h
  refine h.trans_eq ?_
  have h2 := fDistance_parabolicRescale c (-((c : ℝ) ^ 2 * T₁)) (Pr.restrict hD₁)
    (Pl.restrict hD₂) ∅
  rw [parabolicTimes_empty] at h2
  exact h2

/-- The start `α₀` of the convergence window: a limit time before `t` such that every limit time
`α' ≥ t + a/λ²` satisfies `α₀ ≤ α' + δ`. -/
theorem box27RowClose_exists_start {Tinf : ℝ≥0∞} {t : ℝ} (ht : t ∈ limitTimes Tinf) {s : ℝ}
    (hs : s < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α₀ : ℝ, α₀ < t ∧ α₀ ∈ limitTimes Tinf ∧
      ∀ α' ∈ limitTimes Tinf, t + s ≤ α' → α₀ ≤ α' + δ := by
  by_cases hmem : t + s ∈ limitTimes Tinf
  · exact ⟨t + s, by linarith, hmem, fun α' _ h => by linarith⟩
  have hlt : t + s < 0 := by linarith [ht.1]
  have hTle : Tinf ≤ ENNReal.ofReal (-(t + s)) := not_lt.mp fun h => hmem ⟨hlt, h⟩
  have hTtop : Tinf ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTle
  have hR : -t < Tinf.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [ht.1]) hTtop).1 ht.2
  set R := Tinf.toReal
  set m := min δ ((R + t) / 2) with hm
  have hm0 : 0 < m := lt_min hδ (by linarith)
  have hm1 : m ≤ δ := min_le_left _ _
  have hm2 : m ≤ (R + t) / 2 := min_le_right _ _
  refine ⟨-R + m, by linarith [ht.1], ⟨by linarith [ht.1], ?_⟩, fun α' hα' _ => ?_⟩
  · rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith [ht.1]) hTtop]
    linarith
  · have h := (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hα'.1]) hTtop).1 hα'.2
    linarith

/-- **Change of basepoints at a fixed scale** (`Box27DiagonalRowCloseStatement`), over the
row-rescaling identification `Box27RowRescaleIdentStatement`. -/
theorem box27DiagonalRowClose_of_children (hA : Box27RowRescaleIdentStatement) :
    Box27DiagonalRowCloseStatement := by
  intro n _ Y₀ τ₀ Tinf L X hconv htime c _ a b hb ε hε
  by_cases ha0 : 0 ≤ a
  · refine Eventually.of_forall fun j d hd hdT a' b' ha' hab' hb' _ _ => ?_
    exfalso
    linarith
  replace ha0 : a < 0 := lt_of_not_ge ha0
  have hc : (0 : ℝ) < c := NNReal.coe_pos.2 (NeZero.pos c)
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have ht : ((X none).time : ℝ) ∈ limitTimes Tinf := L.limit.subset (X none).time.2
  obtain ⟨e, -, he, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he0 : 0 < e := ENNReal.ofReal_pos.mp he
  set e' : ℝ := e / (2 * c) with he'_def
  have he' : 0 < e' := by positivity
  obtain ⟨α₀, hα₀t, hα₀mem, hα₀le⟩ := box27RowClose_exists_start ht
    (div_neg_of_neg_of_pos ha0 hc2) (pow_pos he' 2)
  have hIcc : Icc α₀ ((X none).time : ℝ) ⊆ limitTimes Tinf :=
    (limitTimes_ordConnected Tinf).out hα₀mem ht
  have hIcc' : Icc α₀ ((X none).time : ℝ) ⊆ (pairFamily L.toSmoothSeq Tinf L.limit none).times := by
    change _ ⊆ L.limit.times
    rw [L.times_eq]
    exact hIcc
  have hB := box27RowClose_tendsto_fDistance_pointedPast L.converges (limitTimes_ordConnected Tinf)
    L.hConcentrated (fun o => (X o).time) (fun o => (X o).point) hconv htime α₀ hα₀t hIcc'
    (ENNReal.ofReal e') (ENNReal.ofReal_pos.2 he')
  filter_upwards [hB, htime] with j hj htj
  intro d hd hdT a' b' ha' hab' hb' h h'
  obtain ⟨hn, hdist⟩ := hj
  set t : ℝ := ((X none).time : ℝ) with ht_def
  set tj : ℝ := ((X (some j)).time : ℝ) with htj_def
  have hab'' : a' ≤ b' := hab'.le
  have hb0 : b' < 0 := lt_of_le_of_lt hb' hb
  -- The row time and the depth.
  have htjmem : tj ∈ limitTimes (L.toSmoothSeq.T j) := (L.rowAt X j c d hd hdT).t₀_mem
  have hdpos : 0 < d - tj := by linarith [htjmem.1]
  -- The unscaled start `α' = t + a'/λ²` of the subwindow.
  set α' : ℝ := t + a' / (c : ℝ) ^ 2 with hα'_def
  have hα'lim : α' ∈ limitTimes Tinf := by
    have h1 := h ⟨le_rfl, hab''⟩
    rw [mem_parabolicTimes] at h1
    have h2 : (a' - -((c : ℝ) ^ 2 * t)) / (c : ℝ) ^ 2 = α' := by
      rw [hα'_def]; field_simp; ring
    rw [h2] at h1
    exact L.limit.subset h1.1
  have hα'row : α' ∈ limitTimes (L.toSmoothSeq.T j) := by
    have h1 := h' ⟨le_rfl, hab''⟩
    have h2 : ENNReal.ofReal (-a') < ENNReal.ofReal ((c : ℝ) ^ 2 * d) := h1.2
    have h3 : -a' < (c : ℝ) ^ 2 * d :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2
    have h4 : -a' / (c : ℝ) ^ 2 < d := by
      rw [div_lt_iff₀ hc2]
      linarith [mul_comm d ((c : ℝ) ^ 2)]
    have h5 := neg_div ((c : ℝ) ^ 2) a'
    refine ⟨hα'lim.1, lt_of_lt_of_le ?_ hdT⟩
    rw [ENNReal.ofReal_lt_ofReal_iff hdpos]
    rw [hα'_def, ← htj]
    linarith
  -- The comparison window `D = [min α₀ α', t]`.
  set μ : ℝ := min α₀ α' with hμ_def
  have hμrow : μ ∈ limitTimes (L.toSmoothSeq.T j) := by
    rcases min_choice α₀ α' with hm | hm <;> rw [hμ_def, hm]
    · exact (hn ⟨le_rfl, hα₀t.le⟩).1
    · exact hα'row
  have hμlim : μ ∈ limitTimes Tinf := by
    rcases min_choice α₀ α' with hm | hm <;> rw [hμ_def, hm]
    · exact hα₀mem
    · exact hα'lim
  have htrow : t ∈ limitTimes (L.toSmoothSeq.T j) := htj ▸ htjmem
  have hD₁ : Icc μ t ⊆ limitTimes (L.toSmoothSeq.T j) ∩ Iic tj := fun s hs =>
    ⟨(limitTimes_ordConnected _).out hμrow htrow hs, hs.2.trans htj.ge⟩
  have hD₂ : Icc μ t ⊆ L.limit.times ∩ Iic t := by
    intro s hs
    refine ⟨?_, hs.2⟩
    rw [L.times_eq]
    exact (limitTimes_ordConnected _).out hμlim ht hs
  have hWD : Icc a' b' ⊆ parabolicTimes (Icc μ t) c (-((c : ℝ) ^ 2 * t)) := by
    intro s hs
    rw [mem_parabolicTimes]
    have h1 : (s - -((c : ℝ) ^ 2 * t)) / (c : ℝ) ^ 2 = t + s / (c : ℝ) ^ 2 := by
      field_simp; ring
    rw [h1]
    have h2 : a' / (c : ℝ) ^ 2 ≤ s / (c : ℝ) ^ 2 := div_le_div_of_nonneg_right hs.1 hc2.le
    have h3 : s / (c : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hc2.le
    have h4 : μ ≤ α' := min_le_right _ _
    constructor <;> linarith
  have hW₁ : Icc a' b' ⊆ parabolicTimes (limitTimes (L.toSmoothSeq.T j) ∩ Iic tj) c
      (-((c : ℝ) ^ 2 * tj)) := by
    intro s hs
    have h1 := hD₁ (hWD hs)
    rw [htj]
    rw [htj] at h1
    exact h1
  rw [hA L X j c d hd hdT (Icc a' b') h' hW₁ _]
  -- Rescaling, padding and the convergence of the pairs of the past.
  set Pr := (pairFamily L.toSmoothSeq Tinf L.limit (some j)).pointedPast (X (some j)).time
    (X (some j)).point with hPr
  set Pl := L.flow.pointedPastPair (X none).time (X none).point with hPl
  have hstep1 := box27RowClose_shiftRescale_le Pr Pl tj t htj c hD₁ hD₂ hWD measurableSet_Icc
    hW₁ h
  have hW₀D : Icc α₀ t ⊆ Icc μ t := Icc_subset_Icc_left (min_le_left _ _)
  have hvol : volume (Icc μ t \ Icc α₀ t) ≤ ENNReal.ofReal (e' ^ 2) := by
    have h1 : t + a / (c : ℝ) ^ 2 ≤ α' := by
      have := div_le_div_of_nonneg_right ha' hc2.le
      linarith
    have h2 := hα₀le α' hα'lim h1
    have h3 : α₀ - e' ^ 2 ≤ μ := le_min (by nlinarith [sq_nonneg e']) (by linarith)
    calc volume (Icc μ t \ Icc α₀ t) ≤ volume (Ico μ α₀) :=
          measure_mono fun s hs => ⟨hs.1.1, lt_of_not_ge fun h => hs.2 ⟨h, hs.1.2⟩⟩
      _ = ENNReal.ofReal (α₀ - μ) := Real.volume_Ico
      _ ≤ ENNReal.ofReal (e' ^ 2) := ENNReal.ofReal_le_ofReal (by linarith)
  have hpad := fDistance_restrict_le_add_of_subset Pr Pl hW₀D hD₁ hD₂
    (measurableSet_Icc.diff measurableSet_Icc).nullMeasurableSet he'.le hvol
  have hdist' : fDistance (Pr.restrict (hW₀D.trans hD₁)) (Pl.restrict (hW₀D.trans hD₂)) ∅ <
      ENNReal.ofReal e' := hdist
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NeZero.ne c)
  calc _ ≤ (c : ℝ≥0∞) * fDistance (Pr.restrict hD₁) (Pl.restrict hD₂) ∅ := hstep1
    _ ≤ (c : ℝ≥0∞) * (fDistance (Pr.restrict (hW₀D.trans hD₁)) (Pl.restrict (hW₀D.trans hD₂)) ∅
          + ENNReal.ofReal e') := by gcongr
    _ < (c : ℝ≥0∞) * (ENNReal.ofReal e' + ENNReal.ofReal e') := by
        rw [mul_comm (c : ℝ≥0∞), mul_comm (c : ℝ≥0∞)]
        exact ENNReal.mul_lt_mul_left hc0 ENNReal.coe_ne_top
          (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hdist')
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add he'.le he'.le, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul hc.le]
        congr 1
        rw [he'_def]
        field_simp
        ring
    _ < ε := heε

end RicciFlow.Bamler.Structure
