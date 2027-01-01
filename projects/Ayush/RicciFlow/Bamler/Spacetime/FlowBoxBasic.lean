/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic

/-!
# Flow-box basics: worldlines of survival, unscathed windows, chains of chart slices

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.1,
Definitions 9.2, 9.3 and 9.6. First steps (lane FB-0 of the flow-box plan, scout S-FLOWBOX) toward
the named hypothesis `UnscathedChartRealizationK` (`Bamler.MetricFlow.ChartRealization`), whose
proof flows the slice ball `B(x, A)` along `∂_𝔱` over a convex time interval.

## Main results

- `survivesTo_chart_of_mem_times`: a chart point survives along its chart line to every time of
  the chart interval (the interval is order-connected, so no segment hypothesis is needed).
- `ordConnected_survivalTimes`: the set `I'_x` of times until which `x` survives is an interval.
- `survivalPoint_eq_chart`: if `x(s) = φ(y, s)` for an atlas chart `φ`, then `x(r) = φ(y, r)` for
  every time `r` of the chart interval until which `x` survives.
- `isWorldlineOn_survivalPoint_survivalTimes`, `isWorldlineOn_survivalPoint`: the survival map
  `t' ↦ x(t')` is an integral curve of `∂_𝔱` on all of `I'_x`, hence on every subset.
- `IsUnscathed.mono`, `IsUnscathed.zero_zero`, `IsUnscathed.max_zero`: monotonicity of
  unscathedness in the radius and the window, and the reduction of a window with a negative end
  to the paper's `T⁻, T⁺ ≥ 0` (Definition 9.6). `max_zero` needs the closed window to meet `I`:
  for `I = (0, 10)`, `t(x) = 5`, `T⁻ = 10`, `T⁺ = -5` the window `[-5, 0]` misses `I`, so
  unscathedness asks for no survival, while `T⁺ = 0` asks for survival on `(0, 5]`.
- `chartSliceEDist_lt_iff`, `exists_chart_of_chartSliceEDist_lt_top`: a finite one-chart distance
  means that one atlas chart contains both points in one time slice.
- `induction_of_sliceEDist_lt_top`: a property that passes between any two points of one atlas
  chart slice at time `t` passes from `x` to every `z` with `d_{g_t}(x, z) < ∞` (induction along
  the chains of `sliceEDist`).
-/

open Set Filter Topology
open DifferentialGeometry
open scoped ENNReal

noncomputable section

namespace RicciFlow.Geometry.RicciFlowSpacetime

universe u

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

section Survival

/-- **Chart lines are worldlines**: a curve that agrees on `T` with the chart line
`r ↦ φ(y, r)` of an atlas chart `φ` is an integral curve of `∂_𝔱` on `T`. -/
theorem isWorldlineOn_of_forall_eq_chart {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (y : φ.Carrier) {γ : ℝ → 𝓜} {T : Set ℝ} (hT : T ⊆ φ.times)
    (hγ : ∀ r (hr : r ∈ T), γ r = φ (y, ⟨r, hT hr⟩)) : 𝓢.IsWorldlineOn γ T :=
  fun _ _ => ⟨φ, hφ, y, eventually_nhdsWithin_of_forall fun r hr => ⟨hT hr, hγ r hr⟩⟩

/-- A chart line: a curve that is `r ↦ φ(y, r)` on the (nonempty) chart interval. -/
theorem exists_chartLine {time : 𝓜 → ℝ} (φ : SpacetimeChart I 𝓜 time) (y : φ.Carrier)
    {t : ℝ} (ht : t ∈ φ.times) : ∃ c : ℝ → 𝓜, ∀ r (hr : r ∈ φ.times), c r = φ (y, ⟨r, hr⟩) := by
  classical
  exact ⟨fun r => if hr : r ∈ φ.times then φ (y, ⟨r, hr⟩) else φ (y, ⟨t, ht⟩),
    fun r hr => dite_eq_left hr⟩

/-- **A chart point survives along its chart line to every time of the chart interval**:
`φ(y, t)` survives until `s` with `φ(y, t)(s) = φ(y, s)`, for an atlas chart `φ` and chart times
`t`, `s` (the segment between them lies in the order-connected chart interval). -/
theorem survivesTo_chart_of_mem_times {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas)
    (y : φ.Carrier) {t s : ℝ} (ht : t ∈ φ.times) (hs : s ∈ φ.times) :
    𝓢.SurvivesTo (φ (y, ⟨t, ht⟩)) s (φ (y, ⟨s, hs⟩)) := by
  have hx : 𝓢.time (φ (y, ⟨t, ht⟩)) = t := 𝓢.time_chart_apply _ _
  have hseg : uIcc t s ⊆ φ.times := φ.ordConnected_times.uIcc_subset ht hs
  obtain ⟨c, hc⟩ := exists_chartLine φ y ht
  refine ⟨c, ?_, ?_, hc s hs⟩
  · rw [hx]
    exact isWorldlineOn_of_forall_eq_chart hφ y hseg fun r hr => hc r (hseg hr)
  · rw [hx]
    exact hc t ht

/-- **Survival along a worldline**: if `γ` is an integral curve of `∂_𝔱` on the segment between
`t(x)` and `t'` with `γ(t(x)) = x`, then `x` survives until every time `σ` of that segment, with
`x(σ) = γ(σ)`. -/
theorem survivesTo_of_isWorldlineOn {x : 𝓜} {γ : ℝ → 𝓜} {t' σ : ℝ}
    (hγ : 𝓢.IsWorldlineOn γ (uIcc (𝓢.time x) t')) (hx : γ (𝓢.time x) = x)
    (hσ : σ ∈ uIcc (𝓢.time x) t') : 𝓢.SurvivesTo x σ (γ σ) :=
  ⟨γ, hγ.mono (uIcc_subset_uIcc left_mem_uIcc hσ), hx, rfl⟩

/-- Survival until `t'` gives survival until every time between `t(x)` and `t'`. -/
theorem mem_survivalTimes_of_mem_uIcc {x : 𝓜} {t' σ : ℝ} (ht' : t' ∈ 𝓢.survivalTimes x)
    (hσ : σ ∈ uIcc (𝓢.time x) t') : σ ∈ 𝓢.survivalTimes x :=
  let ⟨_, _, hγ, hx, _⟩ := ht'
  (survivesTo_of_isWorldlineOn hγ hx hσ).mem_survivalTimes

variable (𝓢) in
/-- **The set `I'_x` of times until which `x` survives is an interval** (journal Definition 9.6;
it contains `t(x)`, `time_mem_survivalTimes`). -/
theorem ordConnected_survivalTimes (x : 𝓜) : (𝓢.survivalTimes x).OrdConnected := by
  refine ⟨fun a ha b hb r hr => ?_⟩
  rcases le_total r (𝓢.time x) with h | h
  · exact mem_survivalTimes_of_mem_uIcc ha (mem_uIcc.2 (Or.inr ⟨hr.1, h⟩))
  · exact mem_survivalTimes_of_mem_uIcc hb (mem_uIcc.2 (Or.inl ⟨h, hr.2⟩))

/-- Of three real numbers, one lies between the other two (in the form used for survival). -/
private theorem mem_uIcc_or_mem_uIcc_or_mem_uIcc (t s r : ℝ) :
    r ∈ uIcc t s ∨ s ∈ uIcc t r ∨ t ∈ uIcc r s := by
  simp only [mem_uIcc]
  rcases le_total t s with h₁ | h₁ <;> rcases le_total t r with h₂ | h₂ <;>
    rcases le_total r s with h₃ | h₃ <;> tauto

/-- **Survival follows a chart line.** If `x(s) = φ(y, s)` for an atlas chart `φ`, then
`x(r) = φ(y, r)` for every time `r` of the chart interval until which `x` survives. (Compare the
worldline of `x` with the chart line on the segment between `r` and `s`, through `t(x)` when
`t(x)` lies between them; integral curves of `∂_𝔱` are unique, `IsWorldlineOn.eqOn`.) -/
theorem survivalPoint_eq_chart {φ : SpacetimeChart I 𝓜 𝓢.time} (hφ : φ ∈ 𝓢.atlas) {x : 𝓜}
    {y : φ.Carrier} {s r : ℝ} (hs : s ∈ 𝓢.survivalTimes x) (hsφ : s ∈ φ.times)
    (hp : 𝓢.survivalPoint x s = φ (y, ⟨s, hsφ⟩)) (hr : r ∈ 𝓢.survivalTimes x)
    (hrφ : r ∈ φ.times) : 𝓢.survivalPoint x r = φ (y, ⟨r, hrφ⟩) := by
  obtain ⟨c, hc⟩ := exists_chartLine φ y hsφ
  have hcw : ∀ {a b : ℝ}, a ∈ φ.times → b ∈ φ.times → 𝓢.IsWorldlineOn c (uIcc a b) :=
    fun ha hb => isWorldlineOn_of_forall_eq_chart hφ y (φ.ordConnected_times.uIcc_subset ha hb)
      fun σ _ => hc σ _
  -- towards `t(x)`: from `s` back to a time `r'` between `t(x)` and `s`
  have back : ∀ {r' : ℝ} (hr'φ : r' ∈ φ.times), r' ∈ uIcc (𝓢.time x) s →
      𝓢.survivalPoint x r' = φ (y, ⟨r', hr'φ⟩) := by
    intro r' hr'φ hr's
    obtain ⟨γ, hγ, hγx, hγs⟩ := survivesTo_survivalPoint hs
    rw [(survivesTo_of_isWorldlineOn hγ hγx hr's).survivalPoint_eq, ← hc r' hr'φ]
    exact (hγ.mono (uIcc_subset_uIcc hr's right_mem_uIcc)).eqOn isPreconnected_uIcc
      (hcw hr'φ hsφ) right_mem_uIcc (by rw [hγs, hp, hc s hsφ]) left_mem_uIcc
  -- away from `t(x)`: from a time `s'` between `t(x)` and `r` on to `r`
  have fwd : ∀ {s' : ℝ} (hs'φ : s' ∈ φ.times), 𝓢.survivalPoint x s' = φ (y, ⟨s', hs'φ⟩) →
      s' ∈ uIcc (𝓢.time x) r → 𝓢.survivalPoint x r = φ (y, ⟨r, hrφ⟩) := by
    intro s' hs'φ hp' hs'r
    obtain ⟨γ, hγ, hγx, hγr⟩ := survivesTo_survivalPoint hr
    rw [← hγr, ← hc r hrφ]
    refine (hγ.mono (uIcc_subset_uIcc hs'r right_mem_uIcc)).eqOn isPreconnected_uIcc
      (hcw hs'φ hrφ) left_mem_uIcc ?_ right_mem_uIcc
    rw [← (survivesTo_of_isWorldlineOn hγ hγx hs'r).survivalPoint_eq, hp', hc s' hs'φ]
  rcases mem_uIcc_or_mem_uIcc_or_mem_uIcc (𝓢.time x) s r with h | h | h
  · exact back hrφ h
  · exact fwd hsφ hp h
  · have htφ : 𝓢.time x ∈ φ.times := φ.ordConnected_times.uIcc_subset hrφ hsφ h
    exact fwd htφ (back htφ left_mem_uIcc) left_mem_uIcc

variable (𝓢) in
/-- **The survival map is an integral curve of `∂_𝔱` on all of `I'_x`**: `t' ↦ x(t')` is, near
every time of `I'_x` and within `I'_x`, a chart line of an atlas chart. -/
theorem isWorldlineOn_survivalPoint_survivalTimes (x : 𝓜) :
    𝓢.IsWorldlineOn (𝓢.survivalPoint x) (𝓢.survivalTimes x) := by
  intro s hs
  obtain ⟨φ, hφ, ⟨y, ⟨s', hs'⟩⟩, hy⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x s)
  obtain rfl : s' = s := (φ.time_eq_of_apply_eq hy).symm.trans (𝓢.time_survivalPoint hs)
  refine ⟨φ, hφ, y, ?_⟩
  filter_upwards [nhdsWithin_mono _ (𝓢.survivalTimes_subset x) (φ.times_mem_nhdsWithin _ hs'),
    self_mem_nhdsWithin] with r hrφ hr
  exact ⟨hrφ, survivalPoint_eq_chart hφ hs hs' hy.symm hr hrφ⟩

/-- **The survival map is a worldline on every set of survival times** (lane FB-0): if `x`
survives until every time of `J`, then `t' ↦ x(t')` is an integral curve of `∂_𝔱` on `J`. -/
theorem isWorldlineOn_survivalPoint {x : 𝓜} {J : Set ℝ} (hJs : J ⊆ 𝓢.survivalTimes x) :
    𝓢.IsWorldlineOn (𝓢.survivalPoint x) J :=
  (𝓢.isWorldlineOn_survivalPoint_survivalTimes x).mono hJs

end Survival

section Unscathed

variable (𝓢) in
/-- Distance balls in a slice grow with the radius. -/
theorem sliceBall_mono (x : 𝓜) {a b : ℝ} (h : a ≤ b) : 𝓢.sliceBall x a ⊆ 𝓢.sliceBall x b :=
  fun _ hz => ⟨hz.1, hz.2.trans_le (ENNReal.ofReal_le_ofReal h)⟩

/-- **Unscathedness is monotone** in the radius and in both ends of the window: if
`P(x; A, -T⁻, T⁺)` is unscathed, so is `P(x; A', -T'⁻, T'⁺)` for `A' ≤ A`, `T'⁻ ≤ T⁻`,
`T'⁺ ≤ T⁺`. -/
theorem IsUnscathed.mono {x : 𝓜} {A Tm Tp A' Tm' Tp' : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp)
    (hA : A' ≤ A) (hm : Tm' ≤ Tm) (hp : Tp' ≤ Tp) : 𝓢.IsUnscathed x A' Tm' Tp' :=
  ⟨h.1.of_isClosed_subset isClosed_closure
      (closure_mono (preimage_mono (𝓢.sliceBall_mono x hA))),
    fun y hy => (inter_subset_inter_left _ (Icc_subset_Icc (by linarith) (by linarith))).trans
      (h.2 y (𝓢.sliceBall_mono x hA hy))⟩

/-- **The window `[t, t]`**: if `P(x; A, -T⁻, T⁺)` is unscathed, so is `P(x; A, 0, 0)` (only the
compactness of the ball is used; every point survives until its own time). -/
theorem IsUnscathed.zero_zero {x : 𝓜} {A Tm Tp : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp) :
    𝓢.IsUnscathed x A 0 0 := by
  refine ⟨h.1, fun y hy r ⟨⟨hr₁, hr₂⟩, _⟩ => ?_⟩
  obtain rfl : r = 𝓢.time y := by rw [hy.1]; linarith
  exact 𝓢.time_mem_survivalTimes y

/-- **Reduction to `T⁻, T⁺ ≥ 0`** (the paper's Definition 9.6 has `T^± ≥ 0`): if
`P(x; A, -T⁻, T⁺)` is unscathed and its closed window `[t - T⁻, t + T⁺]` meets `I`, then
`P(x; A, -max(T⁻, 0), max(T⁺, 0))` is unscathed. A window time `s ∈ I` and `t = t(x)` are
survival times of every point of the ball, and so is every time between them
(`ordConnected_survivalTimes`). The hypothesis `hne` is needed: see the module docstring. -/
theorem IsUnscathed.max_zero {x : 𝓜} {A Tm Tp : ℝ} (h : 𝓢.IsUnscathed x A Tm Tp)
    (hne : (Icc (𝓢.time x - Tm) (𝓢.time x + Tp) ∩ I).Nonempty) :
    𝓢.IsUnscathed x A (max Tm 0) (max Tp 0) := by
  obtain ⟨s, hsw, hsI⟩ := hne
  refine ⟨h.1, fun y hy r ⟨⟨hr₁, hr₂⟩, hrI⟩ => ?_⟩
  have hs : s ∈ 𝓢.survivalTimes y := h.2 y hy ⟨hsw, hsI⟩
  have ht : 𝓢.time x ∈ 𝓢.survivalTimes y := hy.1 ▸ 𝓢.time_mem_survivalTimes y
  by_cases hrw : r ∈ Icc (𝓢.time x - Tm) (𝓢.time x + Tp)
  · exact h.2 y hy ⟨hrw, hrI⟩
  refine (𝓢.ordConnected_survivalTimes y).uIcc_subset ht hs (mem_uIcc.2 ?_)
  obtain ⟨hs₁, hs₂⟩ := hsw
  rw [mem_Icc, not_and_or, not_le, not_le] at hrw
  rcases hrw with h₁ | h₁
  · rcases le_total Tm 0 with hT | hT
    · rw [max_eq_right hT] at hr₁
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [max_eq_left hT] at hr₁
      exact absurd h₁ (not_lt.2 hr₁)
  · rcases le_total Tp 0 with hT | hT
    · rw [max_eq_right hT] at hr₂
      exact Or.inr ⟨by linarith, by linarith⟩
    · rw [max_eq_left hT] at hr₂
      exact absurd h₁ (not_lt.2 hr₂)

end Unscathed

section Chains

/-- **The one-chart distance below a bound** (scout S-FLOWBOX §7(a)): `chartSliceEDist t x y < c`
if and only if some atlas chart `φ` contains `x = φ(a, t)` and `y = φ(b, t)` in its time-`t` slice
with `d_{g'_t}(a, b) < c`. -/
theorem chartSliceEDist_lt_iff {t : ℝ} {x y : 𝓜} {c : ℝ≥0∞} :
    𝓢.chartSliceEDist t x y < c ↔ ∃ φ ∈ 𝓢.atlas, ∃ (a b : φ.Carrier) (s : φ.times),
      (s : ℝ) = t ∧ φ (a, s) = x ∧ φ (b, s) = y ∧ riemannianEDistOf (φ.metric t) a b < c := by
  simp only [chartSliceEDist, iInf_lt_iff, exists_prop]

/-- **A finite one-chart distance means a common chart slice**: if `chartSliceEDist t x y < ∞`,
one atlas chart contains `x` and `y` in its time-`t` slice. (The converse fails: a chart manifold
may be disconnected, and then two points of one chart slice can be at chart distance `∞`.) -/
theorem exists_chart_of_chartSliceEDist_lt_top {t : ℝ} {x y : 𝓜}
    (h : 𝓢.chartSliceEDist t x y < ⊤) :
    ∃ φ ∈ 𝓢.atlas, ∃ (a b : φ.Carrier) (s : φ.times),
      (s : ℝ) = t ∧ φ (a, s) = x ∧ φ (b, s) = y :=
  let ⟨φ, hφ, a, b, s, hs, ha, hb, _⟩ := chartSliceEDist_lt_iff.1 h
  ⟨φ, hφ, a, b, s, hs, ha, hb⟩

/-- **Induction along chains of chart slices** (scout S-FLOWBOX §7(b)). Let `p` be a property of
points of `𝓜` that passes between any two points of one atlas chart slice at time `t`. If `p x`
and `d_{g_t}(x, z) < ∞`, then `p z`: a chain of finite length from `x` to `z` has finite steps,
and each step lies in one chart slice. -/
theorem induction_of_sliceEDist_lt_top {p : 𝓜 → Prop} {t : ℝ} {x z : 𝓜}
    (hstep : ∀ φ ∈ 𝓢.atlas, ∀ (a b : φ.Carrier) (s : φ.times), (s : ℝ) = t →
      p (φ (a, s)) → p (φ (b, s)))
    (hx : p x) (hxz : 𝓢.sliceEDist t x z < ⊤) : p z := by
  have step : ∀ {u v : 𝓜}, 𝓢.chartSliceEDist t u v < ⊤ → p u → p v := by
    intro u v huv hu
    obtain ⟨φ, hφ, a, b, s, hs, rfl, rfl⟩ := exists_chart_of_chartSliceEDist_lt_top huv
    exact hstep φ hφ a b s hs hu
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 hxz
  clear hxz
  induction l generalizing x with
  | nil => exact step hl hx
  | cons w l ih =>
    rw [chainEDist, ENNReal.add_lt_top] at hl
    exact ih (step hl.1 hx) hl.2

end Chains

end RicciFlow.Geometry.RicciFlowSpacetime

end
