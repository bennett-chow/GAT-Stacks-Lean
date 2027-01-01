/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof

/-!
# RS-A: the chart scale and volume constant of `r_*(α)`, fixed by `(H, α)`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Definition 9.20 (`Def_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex`, l.5413–5420) and
the `r_*(α)` clause of Lemma 9.23 (`Lem_smooth_conv_local`, l.5465–5476, its hypotheses at
l.5471). In the proof (l.5477–5481) the radius `r_*` is chosen depending on `α` only, and the
dimensions of the charts are at most `H/4` (Proposition 9.18). This file is checkpoint RS-A of
the `r_*(α)` lane (the project notes §1 step 1, §2), the witness-level input of the
B6 step of Theorem 9.24: the chart scale `r₀` and the volume constant `α₀` of Definition 9.20 are
chosen before the setting, from `(H, α)` alone, under the hypotheses of the margin form of the
`r_*(α)` clause (scale `r ∈ [α, α⁻¹]`, `liminf |B(x_i, r)| ≥ α`, and times of `I^∞` at least `α`
before and after `t(x_∞)`).

## The constants

- The chart scale is `r₀ = min (α/2) (√(α/4))`, so `r₀ ≤ r/2` and `r₀² < α/2`; the chart window
  is `δ = α/2`, which the two time margins provide (`Setting.eventually_Icc_subset_times_of`).
- The volume constant is the minimum over the dimensions `d ≤ ⌊H/4⌋` of
  `ChartRealization.ballVolumeConstant d 1 (α/2) (α r₀/2)`. By the scaling of the model volume,
  `V_{-R⁻²}(ρ) = R^d V_{-1}(ρ/R)` (DG's `modelVolume_neg_sq_scale`), the constant
  `ballVolumeConstant d R β s` of step (4) equals `ballVolumeConstant d 1 β (s/R)`, which is
  monotone in `s/R ≥ s α` (the model volume of curvature `≤ 0` is monotone in the radius).

## Main results

- `Setting.eventually_Icc_subset_times_of`: the uniform time window of step (6) with explicit
  times `s₀ ≤ t(x_∞) - 2δ` and `s ≥ t(x_∞) + 2δ` of `I^∞`.
- `Witness.eventually_half_le_regularBallVolume`: `liminf |B(x_k, r)| ≥ α` gives
  `|B(x_k, r)| ≥ α/2` for large `k`.
- `Witness.eventually_exists_chart_bounds_window_of`: steps (3), (4) and (6) of
  `Witness.eventually_exists_chart_bounds_window` with the chart scale, the window and the volume
  bound given as inputs.
- `ChartRealization.ballVolumeConstant_uniform_lower`: the volume constant of step (4) is
  bounded below uniformly in the scale `R ∈ [α, α⁻¹]` and in the dimension `d ≤ N`.
- `exists_param_chartFlows_window`: the `(H, α)`-uniform form of
  `Witness.exists_uniform_chartFlows_window`. There are `r₀, α₀ > 0` depending only on `(H, α)`
  such that along every subsequence there are chart data of one dimension `n ≤ ⌊H/4⌋` whose chart
  flows satisfy the bounds of Definition 9.20 at `(r₀, α₀)` on the window
  `[t(x_k) - r₀², t(x_k) + r₀²]`.

## Labels

All results are **P**. The two time margins of `exists_param_chartFlows_window` are hypotheses of
the margin form; they are not a ground for C. No D, no K.
-/

open Set Filter Topology
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

section Witness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **Step (6) with explicit times** (the parametric form of
`Setting.exists_eventually_Icc_subset_times`). In the setting of Section 9.4, if `I^∞` contains
times `s₀ ≤ t(x_∞) - 2δ` and `s ≥ t(x_∞) + 2δ`, then `[t(x_k) - δ, t(x_k) + δ] ⊆ I^k` for large
`k`: `[s₀, s] ⊆ I^k` for large `k` (convergence on compact time-intervals), and
`t(x_k) → t(x_∞)`. -/
theorem Setting.eventually_Icc_subset_times_of {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) {s₀ s δ : ℝ} (hs₀ : s₀ ∈ I none) (hs : s ∈ I none)
    (hδ : 0 < δ) (h₀ : s₀ ≤ (xInf.time : ℝ) - 2 * δ) (h₁ : (xInf.time : ℝ) + 2 * δ ≤ s) :
    ∀ᶠ k in atTop,
      Icc (((w.point k).time : ℝ) - δ) ((w.point k).time + δ) ⊆ (P (some k)).times := by
  obtain ⟨-, hev, -⟩ := hS.converges s₀ s ((hS.ordConnected none).out hs₀ hs)
  have htend : Tendsto (fun k => ((w.point k).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)) :=
    w.converges.1
  have hnear := htend.eventually (Ioo_mem_nhds (show (xInf.time : ℝ) - δ < xInf.time by linarith)
    (show (xInf.time : ℝ) < xInf.time + δ by linarith))
  filter_upwards [hev, hnear] with k hk hk'
  intro q hq
  rw [hS.times_eq]
  exact hk.1 ⟨by linarith [hq.1, hk'.1], by linarith [hq.2, hk'.2]⟩

/-- **The volume clause from `liminf ≥ α`.** For a witness of smooth convergence with
`liminf_k |B(x_k, r)| ≥ α > 0`, `r` the witness scale, `|B(x_k, r)| ≥ α/2` for large `k`. -/
theorem Witness.eventually_half_le_regularBallVolume (w : Witness C J hI hIn hcompat xInf)
    {α : ℝ} (hα : 0 < α)
    (h : ENNReal.ofReal α ≤
      liminf (fun n => regularBallVolume hI hIn hcompat (some n) (w.point n) w.scale) atTop) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal (α / 2) ≤ regularBallVolume hI hIn hcompat (some k) (w.point k) w.scale :=
  (eventually_lt_of_lt_liminf (lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff hα).2 (half_lt_self hα)) h)).mono fun _ hk => hk.le

/-- **Steps (3), (4) and (6) at a given chart scale** (the parametric form of
`Witness.eventually_exists_chart_bounds_window`, with the same proof). In the setting of
Section 9.4, let `w` be a witness of smooth convergence with scale `r`, let
`[t(x_k) - δ, t(x_k) + δ] ⊆ I^k` and `|B(x_k, r)| ≥ β > 0` for large `k`, and let
`0 < ρ ≤ r/2` with `ρ² < δ`. For large `k` there is a regular chart `ψ` of `X^k` through `x_k`
(a chart over the unscathed `P(x_k; r)`, `unscathedChartRealizationK`) of dimension
`d ≤ ⌊H/4⌋` (Proposition 9.18), whose chart flow satisfies the bounds of Definition 9.20 at scale
`ρ` with volume constant `ballVolumeConstant d r β (ρ/2)` (`RegularChart.IsChartOver.bounds`),
and whose chart interval has `[t(x_k) - ρ², t(x_k) + ρ²]` in its relative interior. -/
theorem Witness.eventually_exists_chart_bounds_window_of {H : ℝ≥0} (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) {δ β ρ : ℝ}
    (hwin : ∀ᶠ k in atTop,
      Icc (((w.point k).time : ℝ) - δ) ((w.point k).time + δ) ⊆ (P (some k)).times)
    (hβ : 0 < β)
    (hvol : ∀ᶠ k in atTop,
      ENNReal.ofReal β ≤ regularBallVolume hI hIn hcompat (some k) (w.point k) w.scale)
    (hρ : 0 < ρ) (hρR : ρ ≤ w.scale / 2) (hρδ : ρ ^ 2 < δ) :
    ∀ᶠ k in atTop, ∃ d ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1),
      ∃ (ψ : (P (some k)).flow.RegularChart) (hn : ψ.dim = d) (y : ψ.Carrier)
        (ht : ((w.point k).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (y, ⟨_, ht⟩) = w.point k ∧
          ((ψ.toChartFlow y (w.point k).time).castDim hn).Bounds ρ
            (ChartRealization.ballVolumeConstant d w.scale β (ρ / 2)) ∧
          Icc (((w.point k).time : ℝ) - ρ ^ 2) ((w.point k).time + ρ ^ 2) ⊆ ψ.openTimes := by
  set R := w.scale with hRdef
  have hR : 0 < R := w.scale_pos
  have hρm : ρ ^ 2 < min δ (R ^ 2) := lt_min hρδ (by nlinarith)
  set N := ⌊(H : ℝ) / 4⌋₊ with hN
  filter_upwards [w.unscathed, w.curvature, hvol, hwin] with k hunsc hcurv hvk hwk
  obtain ⟨hreg, hunsc⟩ := hunsc
  obtain ⟨_, hcurv⟩ := hcurv
  rw [regularBallVolume, dite_eq_left hreg] at hvk
  obtain ⟨ψ, y, hψ⟩ := unscathedChartRealizationK (P (some k)).flow (hI (some k)) (hIn (some k))
    (hcompat (some k)) ⟨w.point k, hreg⟩ R (R ^ 2) (R ^ 2) hR hunsc
  have hb := hψ.bounds hR hcurv hβ hvk hρ hρR hρδ hwk
  have hsub : Ioo (((w.point k).time : ℝ) - min δ (R ^ 2)) ((w.point k).time + min δ (R ^ 2)) ⊆
      ψ.times := by
    refine fun q hq => hψ.window ⟨⟨?_, ?_⟩, ?_⟩
    · linarith [hq.1, min_le_right δ (R ^ 2)]
    · linarith [hq.2, min_le_right δ (R ^ 2)]
    · exact hwk ⟨by linarith [hq.1, min_le_left δ (R ^ 2)],
        by linarith [hq.2, min_le_left δ (R ^ 2)]⟩
  have hnhds : ∀ q ∈ Icc (((w.point k).time : ℝ) - ρ ^ 2) ((w.point k).time + ρ ^ 2),
      ψ.times ∈ 𝓝 q := fun q hq => mem_of_superset (Ioo_mem_nhds
    (show ((w.point k).time : ℝ) - min δ (R ^ 2) < q by linarith [hq.1])
    (show q < (w.point k).time + min δ (R ^ 2) by linarith [hq.2])) hsub
  have hIl : ∀ q ∈ (P (some k)).times, ∃ q' ∈ (P (some k)).times, q' < q := by
    rw [hS.times_eq]
    exact hS.leftOpen (some k)
  have hdim : ψ.dim ≤ N := ψ.dim_le_floor_of_isHConcentrated (hS.ordConnected_times (some k))
    hIl (hS.hConcentrated (some k)) (hS.almostAlwaysIntrinsic k) y (w.point k).time
    hψ.time_mem (hnhds _ ⟨by linarith [sq_nonneg ρ], by linarith [sq_nonneg ρ]⟩)
  exact ⟨ψ.dim, Finset.mem_range.2 (Nat.lt_succ_of_le hdim), ψ, rfl, y, hψ.time_mem,
    hψ.apply_eq, (ChartFlow.bounds_cast rfl _).2 hb,
    fun q hq => ψ.mem_openTimes_of_mem_nhds (hnhds q hq)⟩

end Witness

/-! ### The volume constant, uniformly in the scale -/

/-- **Scaling of the volume constant**: `ballVolumeConstant d R β s` equals
`ballVolumeConstant d 1 β (s/R)`, since `V_{-R⁻²}(ρ) = R^d V_{-1}(ρ/R)`. -/
private theorem ballVolumeConstant_eq_one (d : ℕ) {R : ℝ} (hR : 0 < R) (β s : ℝ) :
    ChartRealization.ballVolumeConstant d R β s =
      ChartRealization.ballVolumeConstant d 1 β (s / R) := by
  unfold ChartRealization.ballVolumeConstant
  split_ifs with hd
  · rfl
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
    have hK : -(R ^ 2)⁻¹ = -((1 / R) ^ 2) := by rw [one_div, inv_pow]
    have h1 := modelVolume_neg_sq_scale 1 R (s / R) d zero_le_one hR hd1
    have h2 := modelVolume_neg_sq_scale 1 R 1 d zero_le_one hR hd1
    have hRs : R * (s / R) = s := by field_simp
    rw [hRs] at h1
    rw [mul_one] at h2
    rw [hK, h1, h2, mul_div_mul_left _ _ (pow_ne_zero d hR.ne')]
    simp only [one_pow, inv_one]

/-- **Monotonicity of the unit-scale volume constant** in the radius: the model volume of
curvature `-1` is monotone in the radius. -/
private theorem ballVolumeConstant_one_mono (d : ℕ) {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ChartRealization.ballVolumeConstant d 1 β a ≤ ChartRealization.ballVolumeConstant d 1 β b := by
  unfold ChartRealization.ballVolumeConstant
  split_ifs with hd
  · exact le_rfl
  · have hK : -((1 : ℝ) ^ 2)⁻¹ ≤ 0 := by norm_num
    have hpos := ChartRealization.modelVolume_neg_inv_sq_pos hd (R := 1) one_pos
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (ChartRealization.modelVolume_mono_of_nonpos hK d ha hab) hpos.le)
      (div_nonneg hβ zero_le_two)

/-- **The volume constant of step (4), uniformly for scales `R ∈ [α, α⁻¹]`** (RS-A). For `N`,
`α, β, s > 0` there is `v₀ > 0` with `v₀ ≤ ballVolumeConstant d R β s` for every dimension
`d ≤ N` and every `R ∈ [α, α⁻¹]`. Here `ballVolumeConstant d R β s = β/2 · V(s)/V(R)` with
`V = V_{-R⁻²}` the `d`-dimensional model volume (`β` if `d = 0`). By the scaling
`V_{-R⁻²}(ρ) = R^d V_{-1}(ρ/R)` it equals `β/2 · V_{-1}(s/R)/V_{-1}(1)`, and `s/R ≥ s α`; so
`v₀` is the minimum over `d ≤ N` of `ballVolumeConstant d 1 β (s α)`. -/
theorem ChartRealization.ballVolumeConstant_uniform_lower (N : ℕ) {α β s : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hs : 0 < s) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ d ≤ N, ∀ R : ℝ, α ≤ R → R ≤ α⁻¹ →
      v₀ ≤ ChartRealization.ballVolumeConstant d R β s := by
  have hne : (Finset.range (N + 1)).Nonempty := Finset.nonempty_range_add_one
  have hsα : 0 < s * α := mul_pos hs hα
  refine ⟨(Finset.range (N + 1)).inf' hne
    (fun d => ChartRealization.ballVolumeConstant d 1 β (s * α)),
    (Finset.lt_inf'_iff hne).2 fun d _ =>
      ChartRealization.ballVolumeConstant_pos d one_pos hβ hsα, ?_⟩
  intro d hd R hαR hRα
  have hR : 0 < R := hα.trans_le hαR
  refine (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hd))).trans ?_
  rw [ballVolumeConstant_eq_one d hR]
  refine ballVolumeConstant_one_mono d hβ.le hsα.le ?_
  rw [le_div_iff₀ hR]
  calc s * α * R ≤ s * α * α⁻¹ := mul_le_mul_of_nonneg_left hRα hsα.le
    _ = s := mul_inv_cancel_right₀ hα.ne' s

/-! ### The chart data, fixed by `(H, α)` along every subsequence -/

/-- **The chart scale `r₀(α)` and the volume constant `α₀(H, α)`, fixed before the setting**
(RS-A; the `(H, α)`-uniform form of `Witness.exists_uniform_chartFlows_window`). For every `H`
and `α > 0` there are `r₀, α₀ > 0` such that in every setting of Section 9.4 with constant `H`,
for every witness of smooth convergence at `x_∞` of scale `r ∈ [α, α⁻¹]` with
`liminf |B(x_i, r)| ≥ α`, and with times of `I^∞` at most `t(x_∞) - α` and at least
`t(x_∞) + α`, along every subsequence `σ` there are a dimension `n ≤ ⌊H/4⌋`, a further
subsequence `φ₀` and regular charts through `x_{σ(φ₀ k)}` of dimension `n` whose chart flows
satisfy the bounds of Definition 9.20 at `(r₀, α₀)`, with the window
`[t(x_k) - r₀², t(x_k) + r₀²]` in the relative interior of the chart interval. Here
`r₀ = min (α/2) (√(α/4))` and `α₀` is the bound of
`ChartRealization.ballVolumeConstant_uniform_lower` for `d ≤ ⌊H/4⌋`, `β = α/2` and `s = r₀/2`. -/
theorem exists_param_chartFlows_window (H : ℝ≥0) {α : ℝ} (hα : 0 < α) :
    ∃ r₀ α₀ : ℝ, 0 < r₀ ∧ 0 < α₀ ∧
    ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
      (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ),
      Setting P C J H → ∀ (hI : ∀ o, (P o).times.OrdConnected)
      (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (wit : Witness C J hI hIn hcompat xInf),
      α ≤ wit.scale → wit.scale ≤ α⁻¹ →
      ENNReal.ofReal α ≤
        liminf (fun n => regularBallVolume hI hIn hcompat (some n) (wit.point n) wit.scale) atTop →
      (∃ s ∈ I none, s ≤ (xInf.time : ℝ) - α) →
      (∃ s ∈ I none, (xInf.time : ℝ) + α ≤ s) →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ n ∈ Finset.range (⌊(H : ℝ) / 4⌋₊ + 1), ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
        ∃ (ψ : (P (some (σ (φ₀ k)))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
          (ht : ((wit.point (σ (φ₀ k))).time : ℝ) ∈ ψ.times),
          ψ.toSpaceTime (yk, ⟨_, ht⟩) = wit.point (σ (φ₀ k)) ∧
            ((ψ.toChartFlow yk (wit.point (σ (φ₀ k))).time).castDim hn).Bounds r₀ α₀ ∧
            Icc (((wit.point (σ (φ₀ k))).time : ℝ) - r₀ ^ 2)
              ((wit.point (σ (φ₀ k))).time + r₀ ^ 2) ⊆ ψ.openTimes := by
  set r₀ : ℝ := min (α / 2) (Real.sqrt (α / 4)) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (by linarith) (Real.sqrt_pos.2 (by linarith))
  have hr₀α : r₀ ≤ α / 2 := min_le_left _ _
  have hr₀2 : r₀ ^ 2 < α / 2 := by
    have h := pow_le_pow_left₀ hr₀.le (min_le_right (α / 2) (Real.sqrt (α / 4))) 2
    rw [Real.sq_sqrt (by linarith)] at h
    linarith
  obtain ⟨v₀, hv₀, hv⟩ :=
    ChartRealization.ballVolumeConstant_uniform_lower ⌊(H : ℝ) / 4⌋₊ hα (half_pos hα)
      (half_pos hr₀)
  refine ⟨r₀, v₀, hr₀, hv₀, ?_⟩
  intro I P A C J hS hI hIn hcompat xInf wit h1 h2 h4 hm₀ hm₁ σ hσ
  obtain ⟨s₀, hs₀, hs₀T⟩ := hm₀
  obtain ⟨s, hs, hTs⟩ := hm₁
  have hwin := Setting.eventually_Icc_subset_times_of hS wit hs₀ hs (half_pos hα)
    (by linarith) (by linarith)
  have hvol := Witness.eventually_half_le_regularBallVolume wit hα h4
  have hev := Witness.eventually_exists_chart_bounds_window_of hS wit hwin (half_pos hα) hvol hr₀
    (by linarith) hr₀2
  obtain ⟨d, hd, hfreq⟩ :=
    exists_mem_frequently_of_eventually_exists_mem _ (hσ.tendsto_atTop.eventually hev)
  obtain ⟨φ₀, hφ₀, h⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨d, hd, φ₀, hφ₀, fun k => ?_⟩
  obtain ⟨ψ, hn, yk, ht, happ, hb, hwk⟩ := h k
  have hdN : d ≤ ⌊(H : ℝ) / 4⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
  exact ⟨ψ, hn, yk, ht, happ, ⟨hb.isRicciFlowOn, hb.isCompact_closure, hb.curvature,
    (ENNReal.ofReal_le_ofReal (hv d hdN wit.scale h1 h2)).trans hb.volume⟩, hwk⟩

end Bamler.MetricFlow.SmoothConvergence
