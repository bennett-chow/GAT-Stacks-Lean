/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointRepresentationKernel
import RicciFlow.Bamler.MetricFlow.RegularChart

/-!
# Forward chart times of a regular chart in a metric flow pair

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.2,
Definition 9.11 (`Def_regular_pt`, arXiv v2 `synthflow31-arxiv-2.tex` l.4951), used for
Theorem 9.21(d) (`Thm_smooth_convergence_d`, l.5444; proof l.6165–6186) in atlas lane A4 (scout
S-L9, the lead's assignment the related development).

## Finding: chart times may end below `sup I`

Definition 9.11 takes the chart interval `I'` to be a neighbourhood of the time of the regular
point in `I`. The repository's `RegularChart` (conditions (2)–(5) only) asks less: `times` is
order-connected, and a chart time need not lie in `RegularChart.openTimes`. In particular the time
interval of a chart may have a greatest element `t < sup I`. The proof of Theorem 9.21(d) follows
the worldline of a chart point forward to a time `t* > t` (l.6168), which such a chart does not
provide. This file shows that, for the flows of Section 9.4, it cannot happen.

## Main result (new, label P)

- `RegularChart.exists_gt_mem_times_of_isHConcentrated`: in an `H`-concentrated metric flow over
  a left-open interval `I` carrying a conjugate heat flow of full support (the flow of a metric
  flow pair, journal Definition 5.1), every time `t` of a regular chart with a point is followed by
  a later time of the chart, provided `t` is followed by a later time of `I`.

This is not a statement of the paper; it is a fact about metric flow pairs that makes the closed
right end above harmless. It uses no compatibility of charts and no smoothness.

## Proof

The chart image is open in the natural topology (journal Definition 3.32, `isOpen_natural_iff`),
so it contains the parabolic ball `P*(x; r')` about `x = φ(p, t)` for small `r'` with
`t - r'² ∈ I` (left-openness). The conjugate heat flow gives the ball `B(x, r'/4)` of the slice a
mass `c > 0` (full support). By reproduction some point `y` at a later time `t'` close to `t`
gives that ball kernel mass more than `c/2` (`MetricFlow.exists_lt_kernel_apply`), so every
`H`-center `z` of `y` at time `t` is close to `x` (`MetricFlow.dist_lt_of_isHCenter_of_inv_lt`,
journal Lemma 3.26). Comparing kernels through `z`
(`MetricFlow.wassersteinOnePrimal_kernel_le_of_isHCenter`) puts `y` into `P*(x; r')`, hence into
the chart image, so `t'` is a chart time.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal NNReal

noncomputable section

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **Forward chart times** (label P; new, for Theorem 9.21(d) in atlas lane A4). Let `F` be an
`H`-concentrated metric flow over an order-connected, left-open `I`, and `μ` a conjugate heat flow
of `F` of full support on every slice. If `t` is a time of a regular chart `φ` with a point `p`,
and `I` has a time after `t`, then `φ` has a time after `t`. The chart image is open in the natural
topology and the later points whose `H`-centers approach `φ(p, t)` lie in it. -/
theorem RegularChart.exists_gt_mem_times_of_isHConcentrated {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (hμ : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ) (φ : F.RegularChart)
    (p : φ.Carrier) {t : ℝ} (ht : t ∈ φ.times) (hlater : ∃ s ∈ I, t < s) :
    ∃ s ∈ φ.times, t < s := by
  classical
  have htI : t ∈ I := φ.times_subset ht
  set x : F.SpaceTime := φ.toSpaceTime (p, ⟨t, ht⟩)
  obtain ⟨r₀, hr₀, hball⟩ :=
    (isOpen_natural_iff F _).mp φ.isOpen_range_toSpaceTime x ⟨_, rfl⟩
  -- a radius `r' ≤ r₀` with `t - r'² ∈ I`
  obtain ⟨s₀, hs₀, hs₀t⟩ := hIl t htI
  set r' : ℝ≥0 := min r₀ ⟨Real.sqrt (t - s₀), Real.sqrt_nonneg _⟩
  have hr'0 : 0 < r' := lt_min hr₀ (by
    change (0 : ℝ) < Real.sqrt (t - s₀); exact Real.sqrt_pos.2 (by linarith))
  have hr'le : r' ≤ r₀ := min_le_left _ _
  have hr'sq : (r' : ℝ) ^ 2 ≤ t - s₀ := by
    have h1 : (r' : ℝ) ≤ Real.sqrt (t - s₀) := by
      have := (min_le_right r₀ ⟨Real.sqrt (t - s₀), Real.sqrt_nonneg _⟩ : r' ≤ _)
      exact_mod_cast this
    have h2 := pow_le_pow_left₀ r'.coe_nonneg h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hxt : ((x.time : ℝ)) = t := rfl
  have hb : (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ∈ I := by
    refine hI.out hs₀ htI ⟨?_, ?_⟩ <;> push_cast <;> nlinarith [sq_nonneg (r' : ℝ)]
  have hsub := hball r' hr'0 hr'le hb
  -- the mass of a small ball about the slice point
  set ρ : ℝ := (r' : ℝ) / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set xp := φ.slice ⟨t, ht⟩ p
  set m := (μ.probability ⟨t, htI⟩ : Measure (F.Slice ⟨t, htI⟩)) (Metric.ball xp ρ)
  have hm0 : 0 < m := by
    have hmem : xp ∈ (μ.probability ⟨t, htI⟩ : Measure (F.Slice ⟨t, htI⟩)).support := by
      rw [hμ]; trivial
    exact (Measure.mem_support_iff_forall xp).1 hmem _ (Metric.ball_mem_nhds xp hρ0)
  have hmtop : m ≠ ⊤ := measure_ne_top _ _
  set c : ℝ := m.toReal
  have hc0 : 0 < c := ENNReal.toReal_pos hm0.ne' hmtop
  set A : ℝ := 2 / c with hA
  have hA0 : 0 < A := by positivity
  have hAm : (ENNReal.ofReal A)⁻¹ < m := by
    rw [← ENNReal.ofReal_inv_of_pos hA0, hA, inv_div, ← ENNReal.ofReal_toReal hmtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hc0).2 (by linarith)
  -- a later time `t'`
  obtain ⟨s₁, hs₁, hts₁⟩ := hlater
  set B : ℝ := ρ ^ 2 / ((A + 1) * ((H : ℝ) + 1))
  have hB : 0 < B := by positivity
  set Δ : ℝ := min (s₁ - t) (min ((r' : ℝ) ^ 2) B)
  have hΔ0 : 0 < Δ := lt_min (by linarith) (lt_min (by positivity) hB)
  have hΔ1 : Δ ≤ s₁ - t := min_le_left _ _
  have hΔ2 : Δ ≤ (r' : ℝ) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hΔ3 : Δ ≤ B := (min_le_right _ _).trans (min_le_right _ _)
  set t' := t + Δ
  have htt' : t < t' := by linarith
  have hΔρ : Δ * ((A + 1) * ((H : ℝ) + 1)) ≤ ρ ^ 2 := by
    rwa [le_div_iff₀ (by positivity)] at hΔ3
  have ht'I : t' ∈ I := hI.out htI hs₁ ⟨htt'.le, by linarith⟩
  have hle : (⟨t, htI⟩ : I) ≤ ⟨t', ht'I⟩ := htt'.le
  -- a later point whose kernel charges the ball, and its `H`-center
  obtain ⟨y, hy⟩ := F.exists_lt_kernel_apply μ ⟨t, htI⟩ ⟨t', ht'I⟩ hle
    Metric.isOpen_ball.measurableSet hAm
  obtain ⟨z, hz⟩ := F.exists_isHCenter hH ⟨t, htI⟩ ⟨t', ht'I⟩ hle y
  have hd : dist z xp < ρ + Real.sqrt (A * ((H : ℝ) * (t' - t))) :=
    F.dist_lt_of_isHCenter_of_inv_lt ⟨t, htI⟩ ⟨t', ht'I⟩ hle hz hA0 hy
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have hsq1 : Real.sqrt (A * ((H : ℝ) * (t' - t))) ≤ ρ := by
    rw [Real.sqrt_le_left hρ0.le, show t' - t = Δ by ring]
    nlinarith [mul_nonneg hA0.le hH0, mul_nonneg hΔ0.le hH0, mul_nonneg hΔ0.le hA0.le]
  have hsq2 : Real.sqrt ((H : ℝ) * (t' - t)) ≤ ρ := by
    rw [Real.sqrt_le_left hρ0.le, show t' - t = Δ by ring]
    nlinarith [mul_nonneg hA0.le hH0, mul_nonneg hΔ0.le hH0, mul_nonneg hΔ0.le hA0.le]
  -- `y` lies in the parabolic ball `P*(x; r')`
  have hsr : (⟨(x.time : ℝ) - (r' ^ 2 : ℝ≥0), hb⟩ : I) ≤ ⟨t, htI⟩ := by
    change (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ≤ t
    push_cast; nlinarith [sq_nonneg (r' : ℝ)]
  have hW := F.wassersteinOnePrimal_kernel_le_of_isHCenter ⟨(x.time : ℝ) - (r' ^ 2 : ℝ≥0), hb⟩
    ⟨t, htI⟩ ⟨t', ht'I⟩ hsr hle hz xp
  have hmemB : (⟨⟨t', ht'I⟩, y⟩ : F.SpaceTime) ∈ F.parabolicBall x r' hb := by
    refine ⟨hsr.trans hle, ?_, ?_⟩
    · change t' ≤ t + ((r' ^ 2 : ℝ≥0) : ℝ)
      push_cast
      linarith
    · rw [wassersteinOnePrimal_comm]
      refine lt_of_le_of_lt hW ?_
      rw [edist_dist, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) dist_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      change Real.sqrt ((H : ℝ) * (t' - t)) + dist z xp < (r' : ℝ)
      linarith
  obtain ⟨⟨_, s'⟩, hs'⟩ := hsub hmemB
  have hs't : (s' : ℝ) = t' := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hs'
  exact ⟨t', hs't ▸ s'.2, htt'⟩

end Bamler.MetricFlow
