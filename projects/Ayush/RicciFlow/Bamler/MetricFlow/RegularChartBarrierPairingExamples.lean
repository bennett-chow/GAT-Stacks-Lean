/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairing
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierExamples
import RicciFlow.Bamler.MetricFlow.RegularChartIntrinsic
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicExamples
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-!
# Consumers of Claim 9.19.1

Companion of `RicciFlow.Bamler.MetricFlow.RegularChartBarrierPairing` (blueprint bp919, CP2
stage 3): consumers of the final form `RegularChart.exists_mul_measure_image_ball_le_initial`
of Claim 9.19.1 (unconditional) that use **both** of its conclusions, with `μ` the actual
backward kernel flow.

* `RegularChart.exists_mul_one_sub_le_kernel_image_ball_of_isHCenter`, on an abstract chart.
  Take `μ = ν_{x;·}`, the backward kernel flow of `x = φ_{t₂}(p)` (`kernelFlowFrom`).
  - The first conclusion (moving balls stay in the terminal `ρ/10`-ball) makes the chart ball at
    time `t` relatively compact. So ball agreement
    (`RegularChart.ChartBallsAgreeAt.image_riemannianBallOf`) maps it onto a metric ball.
  - Chebyshev's inequality at an `H`-center (`kernel_compl_ball_le_of_isHCenter`) bounds the
    mass of that ball from below.
  - The second conclusion (the mass inequality) carries the bound to the initial time.

  The result is the finite-time form of the first display in the proof of Lemma 9.19(a) (TeX
  l.5241–5247): `c₁ (1 - H (t₂ - t) / (c₁ρ/2)²) ≤ ν_{x;t₁}(φ_{t₁}(B_{g'_{t₁}}(p, c₀ρ)))`. It is
  adapted from the consumer `RAir2.mass_lower_bound_of_isHCenter` of the review R-AIR2.
* On the shrinking round sphere (`sphereFlow`, `sphereChart`): the same bound, with every
  hypothesis except the `H`-center and its distance to `φ_t(p)` discharged. The geometric
  hypotheses come from `sphereChart_exists_scale_curvDerivNorm_le`, ball agreement from the chart
  intrinsic step (the flow is intrinsic at every time).
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

/-- **Initial mass from an `H`-center** (Claim 9.19.1 applied to the backward kernel): the
finite-time form of the first display in the proof of Lemma 9.19(a) (Bamler, Inventiones 2023,
TeX l.5241–5247).

For `n ≥ 1` and `A` take the constants `0 < c₁ ≤ c₀ < 1/10` of Claim 9.19.1
(`RegularChart.exists_mul_measure_image_ball_le_initial`). Assume the hypotheses of the Claim
at `p`, `t₁ ≤ t₂` and `ρ`. Let `t ∈ [t₁, t₂)` be a time at which chart balls around `p` agree
up to radius `c₁ρ`, and `z` an `H`-center of `x = φ_{t₂}(p)` at time `t` with
`d_t(φ_t(p), z) < c₁ρ/2`. Then
`c₁ (1 - H (t₂ - t) / (c₁ρ/2)²) ≤ ν_{x;t₁}(φ_{t₁}(B_{g'_{t₁}}(p, c₀ρ)))`.

Proof: apply the Claim at the centre `q = p` to the backward kernel flow `μ = ν_{x;·}`
(`kernelFlowFrom`).
* Its first conclusion puts `B_{g'_t}(p, c₁ρ)` in the compact closure of `B_{g'_{t₂}}(p, ρ)`. So
  ball agreement gives `φ_t(B_{g'_t}(p, c₁ρ)) = B(φ_t(p), c₁ρ) ⊇ B(z, c₁ρ/2)`.
* Chebyshev's inequality at `z` bounds `ν_{x;t}(B(z, c₁ρ/2))` from below.
* The second conclusion carries the bound to `t₁`. -/
theorem RegularChart.exists_mul_one_sub_le_kernel_image_ball_of_isHCenter (n : ℕ) (hn : n ≠ 0)
    (A : ℝ) :
    ∃ c₀ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 / 10 ∧
      ∀ {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (φ : F.RegularChart), φ.dim = n →
      ∀ (p : φ.Carrier) {t₁ t₂ ρ : ℝ} (h₁ : t₁ ∈ φ.times) (h₂ : t₂ ∈ φ.times),
        0 < ρ → t₂ - t₁ ≤ A * ρ ^ 2 →
        IsCompact (closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ}) →
        (∀ z ∈ StdParabolic.parabolicNbhd φ.metric p t₂ ρ (-(t₂ - t₁)),
          CheegerGromovCompactness.curvDerivNorm 0 (φ.metric z.1) z.2 ≤ (ρ ^ 2)⁻¹) →
        ∀ (t : ℝ) (ht : t ∈ Icc t₁ t₂) (htt : t < t₂),
        φ.ChartBallsAgreeAt p ⟨t, φ.times_subset (φ.ordConnected_times.out h₁ h₂ ht)⟩
          (c₁ * ρ) →
        ∀ z : F.Slice ⟨t, φ.times_subset (φ.ordConnected_times.out h₁ h₂ ht)⟩,
        F.IsHCenter H ⟨t, φ.times_subset (φ.ordConnected_times.out h₁ h₂ ht)⟩
          ⟨t₂, φ.times_subset h₂⟩ htt.le (φ.slice ⟨t₂, h₂⟩ p) z →
        edist (φ.slice ⟨t, φ.ordConnected_times.out h₁ h₂ ht⟩ p) z <
          ENNReal.ofReal (c₁ * ρ / 2) →
        ENNReal.ofReal c₁ *
            (1 - ENNReal.ofReal ((H : ℝ) * (t₂ - t)) / ENNReal.ofReal (c₁ * ρ / 2) ^ 2) ≤
          F.kernel ⟨t₁, φ.times_subset h₁⟩ ⟨t₂, φ.times_subset h₂⟩ (ht.1.trans ht.2)
              (φ.slice ⟨t₂, h₂⟩ p)
            (φ.slice ⟨t₁, h₁⟩ ''
              {y | riemannianEDistOf (φ.metric t₁) p y < ENNReal.ofReal (c₀ * ρ)}) := by
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀, hclaim⟩ :=
    RegularChart.exists_mul_measure_image_ball_le_initial.{u} n hn A
  refine ⟨c₀, c₁, hc₁, hc₁₀, hc₀, ?_⟩
  intro I F H φ hdim p t₁ t₂ ρ h₁ h₂ hρ hT hcpt hcurv t ht htt hagree z hz hzp
  have htφ : t ∈ φ.times := φ.ordConnected_times.out h₁ h₂ ht
  -- the backward kernel flow of `x = φ_{t₂}(p)` over `[t₁, t₂)`
  have hJ : Ico t₁ t₂ ⊆ I := fun s hs =>
    φ.times_subset (φ.ordConnected_times.out h₁ h₂ (Ico_subset_Icc_self hs))
  set x := φ.slice ⟨t₂, h₂⟩ p
  let μ := kernelFlowFrom F ⟨t₂, φ.times_subset h₂⟩ x hJ fun s hs => hs.2.le
  have hpp : riemannianEDistOf (φ.metric t₂) p p < ENNReal.ofReal (ρ / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (half_pos hρ)
  obtain ⟨hmove, hmass⟩ :=
    hclaim F φ hdim p h₁ h₂ (ht.1.trans ht.2) hρ hT hcpt hcurv hJ μ p hpp
  have htIco : t ∈ Ico t₁ t₂ := ⟨ht.1, htt⟩
  -- (i) the first conclusion makes the chart ball at time `t` relatively compact
  have hballK : riemannianBallOf (φ.metric t) p (c₁ * ρ) ⊆
      closure {y | riemannianEDistOf (φ.metric t₂) p y < ENNReal.ofReal ρ} := by
    intro y hy
    have hy0 : riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal (c₁ * ρ) := hy
    have hy' : riemannianEDistOf (φ.metric t) p y < ENNReal.ofReal (c₀ * ρ) :=
      lt_of_lt_of_le hy0 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc₁₀ hρ.le))
    refine subset_closure (lt_of_lt_of_le (hmove t ht hy') (ENNReal.ofReal_le_ofReal ?_))
    linarith
  have himage : φ.slice ⟨t, htφ⟩ '' riemannianBallOf (φ.metric t) p (c₁ * ρ) =
      Metric.ball (φ.slice ⟨t, htφ⟩ p) (c₁ * ρ) :=
    hagree.image_riemannianBallOf htφ le_rfl hcpt hballK
  -- (ii) the `c₁ρ/2`-ball around the `H`-center lies in the image of the chart ball
  have hsub : Metric.ball z (c₁ * ρ / 2) ⊆
      φ.slice ⟨t, htφ⟩ '' riemannianBallOf (φ.metric t) p (c₁ * ρ) := by
    rw [himage]
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have hzp' : dist (φ.slice ⟨t, htφ⟩ p) z < c₁ * ρ / 2 := by
      rw [edist_dist] at hzp
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hzp
    calc dist y (φ.slice ⟨t, htφ⟩ p) ≤ dist y z + dist z (φ.slice ⟨t, htφ⟩ p) :=
          dist_triangle _ _ _
      _ < c₁ * ρ / 2 + c₁ * ρ / 2 := by rw [dist_comm z]; exact add_lt_add hy hzp'
      _ = c₁ * ρ := by ring
  -- (iii) Chebyshev's inequality at the `H`-center (CP1, BB1)
  have hcheb := kernel_compl_ball_le_of_isHCenter F _ _ htt.le hz
    (show 0 < c₁ * ρ / 2 by positivity)
  have hprob : 1 - ENNReal.ofReal ((H : ℝ) * (t₂ - t)) / ENNReal.ofReal (c₁ * ρ / 2) ^ 2 ≤
      F.kernel ⟨t, φ.times_subset htφ⟩ ⟨t₂, φ.times_subset h₂⟩ htt.le x
        (Metric.ball z (c₁ * ρ / 2)) := by
    have h1 := prob_add_prob_compl
      (μ := F.kernel ⟨t, φ.times_subset htφ⟩ ⟨t₂, φ.times_subset h₂⟩ htt.le x)
      (Metric.isOpen_ball (x := z) (ε := c₁ * ρ / 2)).measurableSet
    calc 1 - ENNReal.ofReal ((H : ℝ) * (t₂ - t)) / ENNReal.ofReal (c₁ * ρ / 2) ^ 2
        ≤ 1 - F.kernel ⟨t, φ.times_subset htφ⟩ ⟨t₂, φ.times_subset h₂⟩ htt.le x
            (Metric.ball z (c₁ * ρ / 2))ᶜ := tsub_le_tsub_left hcheb 1
      _ ≤ _ := tsub_le_iff_right.2 h1.ge
  -- (iv) chain with the mass inequality of Claim 9.19.1
  have hmono : F.kernel ⟨t, φ.times_subset htφ⟩ ⟨t₂, φ.times_subset h₂⟩ htt.le x
      (Metric.ball z (c₁ * ρ / 2)) ≤ (μ.probability ⟨t, htIco⟩).toMeasure
        (φ.slice ⟨t, htφ⟩ '' {y | riemannianEDistOf (φ.metric t) p y <
          ENNReal.ofReal (c₁ * ρ)}) :=
    measure_mono hsub
  calc ENNReal.ofReal c₁ *
        (1 - ENNReal.ofReal ((H : ℝ) * (t₂ - t)) / ENNReal.ofReal (c₁ * ρ / 2) ^ 2)
      ≤ ENNReal.ofReal c₁ * (μ.probability ⟨t, htIco⟩).toMeasure
          (φ.slice ⟨t, htφ⟩ '' {y | riemannianEDistOf (φ.metric t) p y <
            ENNReal.ofReal (c₁ * ρ)}) := by gcongr; exact hprob.trans hmono
    _ ≤ _ := hmass t htIco

section Sphere

open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **Claim 9.19.1 with the backward kernel on the shrinking round sphere**, unconditional. For
`t₁ < t₂ < 0` there are `0 < c₁ ≤ c₀ < 1/10` and a scale `ρ > 0` with the following property.
Let `p` be a point, `t ∈ [t₁, t₂)`, and `z` an `H`-center of `x = φ_{t₂}(p)` at time `t` within
`c₁ρ/2` of `φ_t(p)`. Then `c₁ (1 - H (t₂ - t) / (c₁ρ/2)²) ≤ ν_{x;t₁}(φ_{t₁}(B_{g'_{t₁}}(p, c₀ρ)))`.

Every other hypothesis is discharged:
* the geometric ones by `sphereChart_exists_scale_curvDerivNorm_le`;
* ball agreement by the chart intrinsic step, since the flow is intrinsic at every time.

The conjugate heat flow is the actual backward kernel flow, and both conclusions of the Claim
are used. -/
example {H : ℝ≥0} {t₁ t₂ : Iio (0 : ℝ)} (h₁₂ : t₁ < t₂) :
    ∃ c₀ c₁ ρ : ℝ, 0 < c₁ ∧ c₁ ≤ c₀ ∧ c₀ < 1 / 10 ∧ 0 < ρ ∧
      ∀ (p : sphereChart.Carrier) (t : Iio (0 : ℝ)), t₁ ≤ t → ∀ (ht₂ : t < t₂)
        (z : sphereFlow.Slice t),
        sphereFlow.IsHCenter H t t₂ ht₂.le (sphereChart.slice ⟨t₂, t₂.2⟩ p) z →
        edist (sphereChart.slice ⟨t, t.2⟩ p) z < ENNReal.ofReal (c₁ * ρ / 2) →
        ENNReal.ofReal c₁ * (1 - ENNReal.ofReal ((H : ℝ) * ((t₂ : ℝ) - t)) /
            ENNReal.ofReal (c₁ * ρ / 2) ^ 2) ≤
          sphereFlow.kernel t₁ t₂ h₁₂.le (sphereChart.slice ⟨t₂, t₂.2⟩ p)
            (sphereChart.slice ⟨t₁, t₁.2⟩ ''
              {y | riemannianEDistOf (sphereChart.metric t₁) p y < ENNReal.ofReal (c₀ * ρ)}) := by
  obtain ⟨ρ, hρ, hgeom⟩ :=
    sphereChart_exists_scale_curvDerivNorm_le (t₁ := t₁) (t₂ := t₂) h₁₂.le t₂.2
  obtain ⟨c₀, c₁, hc₁, hc₁₀, hc₀, h⟩ :=
    RegularChart.exists_mul_one_sub_le_kernel_image_ball_of_isHCenter 2 two_ne_zero
      (((t₂ : ℝ) - t₁) / ρ ^ 2)
  refine ⟨c₀, c₁, ρ, hc₁, hc₁₀, hc₀, hρ, fun p t ht₁ ht₂ z hz hzp => ?_⟩
  have hT : (t₂ : ℝ) - t₁ ≤ ((t₂ : ℝ) - t₁) / ρ ^ 2 * ρ ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
  have hacc : IsLeftAccumulationTime (Iio (0 : ℝ)) t := by
    obtain ⟨s, hs, hst⟩ := forall_exists_lt_Iio t t.2
    exact isLeftAccumulationTime_of_ordConnected ordConnected_Iio t ⟨⟨s, hs⟩, hst⟩
  exact h sphereFlow sphereChart rfl p (t₁ := t₁) (t₂ := t₂) t₁.2 t₂.2 hρ hT (hgeom p).1
    (hgeom p).2 t ⟨ht₁, ht₂.le⟩ ht₂
    (sphereChart.chartBallsAgreeAt_of_isIntrinsicAt hacc
      (isIntrinsic_evolving ordConnected_Iio _ _ _ t) p _) z hz hzp

end Sphere

end Bamler.MetricFlow

end
