/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChartForward
import RicciFlow.Bamler.MetricFlow.ConvergenceChartKernelPair

/-!
# Chart times of atlas members are interior; Theorem 9.21(b) for every pair of members

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21(b) (`Thm_smooth_convergence_b`, arXiv v2 `synthflow31-arxiv-2.tex`), in the owner's
atlas form (F0's `HeatKernelPairTendsto`). Review R-A35 of IC-112, advisory A1, after atlas lane
A4 (IC-118).

## Main results

- `RegularChart.exists_lt_mem_times_of_isHConcentrated`: in an `H`-concentrated metric flow over
  an order-connected, left-open interval, every time of a regular chart with a point is preceded
  by an earlier time of the chart (the left-end companion of A4's
  `RegularChart.exists_gt_mem_times_of_isHConcentrated`; no full support is needed). Label P.
- `ConvergenceChart.mem_interior_times`: under `Setting`, a chart time of a member with a point,
  followed by a time of `I^∞`, is interior to the member's chart times. Label P.
- `ConvergenceChart.heatKernelPairTendsto_all`: F0's `HeatKernelPairTendsto Kα Kβ` for every pair
  of members, from `Setting` alone (IC-112's `heatKernel_pair_tendsto_of_mem_interior` and
  `mem_interior_times`). Label C given `Setting`, on IC-112's statement-level grounds only
  (subsequential atlas form with F0's pointwise (b), V-9's sign).
- `ConvergenceChart.mem_openTimes`: such a chart time `t < s` lies in `openTimes`, so IC-112's
  `openTimes` premise is a route restriction. Label P.

## Proof of the left end

The chart image is open in the natural topology, so it contains the parabolic ball `P*(x; r')`
about `x = φ(p, t)` for small `r'` with `t - r'² ∈ I`. An `H`-center `z` of `x` at
`t - Δ`, `Δ = r'²/(4(H + 1))`, satisfies `d_{W₁}(ν_{x; t - r'²}, ν_{z; t - r'²}) ≤ √(HΔ) < r'`,
so `(t - Δ, z)` lies in `P*(x; r')`, hence in the chart image.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **Backward chart times** (label P; R-A35's `bwd`): in an `H`-concentrated metric flow over an
order-connected, left-open `I`, every time `t` of a regular chart `φ` with a point `p` is preceded
by an earlier time of `φ`. The chart image contains the parabolic ball `P*(x; r')` and an
`H`-center of `x = φ(p, t)` at a slightly earlier time lies in it. -/
theorem RegularChart.exists_lt_mem_times_of_isHConcentrated {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {H : ℝ≥0}
    (hH : F.IsHConcentrated H) (φ : F.RegularChart)
    (p : φ.Carrier) {t : ℝ} (ht : t ∈ φ.times) :
    ∃ s ∈ φ.times, s < t := by
  classical
  have htI : t ∈ I := φ.times_subset ht
  set x : F.SpaceTime := φ.toSpaceTime (p, ⟨t, ht⟩)
  obtain ⟨r₀, hr₀, hball⟩ :=
    (isOpen_natural_iff F _).mp φ.isOpen_range_toSpaceTime x ⟨_, rfl⟩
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
  -- an earlier time `t' = t - Δ` with `√(H Δ) < r'` and `Δ ≤ r'²`
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  set Δ : ℝ := (r' : ℝ) ^ 2 / (4 * ((H : ℝ) + 1)) with hΔ
  have hr2 : (0 : ℝ) < (r' : ℝ) ^ 2 := by positivity
  have hΔ0 : 0 < Δ := by positivity
  have hΔr : Δ ≤ (r' : ℝ) ^ 2 := by
    rw [hΔ, div_le_iff₀ (by positivity)]
    nlinarith
  have hHΔ : (H : ℝ) * Δ < (r' : ℝ) ^ 2 := by
    have : (H : ℝ) * Δ = (r' : ℝ) ^ 2 * ((H : ℝ) / (4 * ((H : ℝ) + 1))) := by
      rw [hΔ]; field_simp
    rw [this]
    have hq : (H : ℝ) / (4 * ((H : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    nlinarith
  set t' := t - Δ
  have ht't : t' < t := by linarith
  have ht'I : t' ∈ I := hI.out hb htI ⟨by
    change (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ≤ t - Δ
    push_cast; change t - (r' : ℝ) ^ 2 ≤ t - Δ; linarith, ht't.le⟩
  have hle : (⟨t', ht'I⟩ : I) ≤ ⟨t, htI⟩ := ht't.le
  set xp := φ.slice ⟨t, ht⟩ p
  obtain ⟨z, hz⟩ := F.exists_isHCenter hH ⟨t', ht'I⟩ ⟨t, htI⟩ hle xp
  have hsr : (⟨(x.time : ℝ) - (r' ^ 2 : ℝ≥0), hb⟩ : I) ≤ ⟨t', ht'I⟩ := by
    change (x.time : ℝ) - (r' ^ 2 : ℝ≥0) ≤ t - Δ
    push_cast; change t - (r' : ℝ) ^ 2 ≤ t - Δ; linarith
  have hW := F.wassersteinOnePrimal_kernel_le_of_isHCenter ⟨(x.time : ℝ) - (r' ^ 2 : ℝ≥0), hb⟩
    ⟨t', ht'I⟩ ⟨t, htI⟩ hsr hle hz z
  have hsqrt : Real.sqrt ((H : ℝ) * (t - t')) < (r' : ℝ) := by
    rw [show t - t' = Δ by ring, Real.sqrt_lt' (by positivity)]
    exact hHΔ
  have hmemB : (⟨⟨t', ht'I⟩, z⟩ : F.SpaceTime) ∈ F.parabolicBall x r' hb := by
    refine ⟨hsr, ?_, ?_⟩
    · change t' ≤ t + ((r' ^ 2 : ℝ≥0) : ℝ)
      push_cast
      nlinarith
    · refine lt_of_le_of_lt hW ?_
      rw [edist_self, add_zero, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hsqrt
  obtain ⟨⟨_, s'⟩, hs'⟩ := hsub hmemB
  have hs't : (s' : ℝ) = t' := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) hs'
  exact ⟨t', hs't ▸ s'.2, ht't⟩

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Chart times of members are interior** (label P; R-A35): under `Setting`, a chart time `t`
of a member with a point, followed by a time `s` of `X^∞`, is interior to the member's chart
times (no right end: `RegularChart.exists_gt_mem_times_of_isHConcentrated`; no left end:
`RegularChart.exists_lt_mem_times_of_isHConcentrated`). -/
theorem ConvergenceChart.mem_interior_times {H : ℝ≥0} (hS : Setting P C J H)
    (K : ConvergenceChart P C J) (q : K.lim.Carrier) {t s : ℝ} (ht : t ∈ K.lim.times)
    (hs : s ∈ (P none).times) (hts : t < s) : t ∈ interior K.lim.times := by
  have heq : (P none).times = I none := (P none).subset.antisymm (hS.fullyDefined none)
  have hI : (P none).times.OrdConnected := hS.ordConnected_times none
  have hIl : ∀ t ∈ (P none).times, ∃ s ∈ (P none).times, s < t := by
    intro t ht
    rw [heq] at ht ⊢
    exact hS.leftOpen none t ht
  obtain ⟨b, hb, htb⟩ := K.lim.exists_gt_mem_times_of_isHConcentrated hI hIl
    (hS.hConcentrated none) (P none).conjugate (P none).fullSupport q ht ⟨s, hs, hts⟩
  obtain ⟨a, ha, hat⟩ :=
    K.lim.exists_lt_mem_times_of_isHConcentrated hI hIl (hS.hConcentrated none) q ht
  rw [mem_interior_iff_mem_nhds]
  exact mem_of_superset (Ioo_mem_nhds hat htb)
    (Ioo_subset_Icc_self.trans (K.lim.ordConnected_times.out ha hb))

/-- **Theorem 9.21(b) for every pair of members** (label C given `Setting`; R-A35): F0's
`HeatKernelPairTendsto Kα Kβ`, from IC-112's `heatKernel_pair_tendsto_of_mem_interior` and
`ConvergenceChart.mem_interior_times`. -/
theorem ConvergenceChart.heatKernelPairTendsto_all {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) : HeatKernelPairTendsto Kα Kβ := by
  intro p q s t hs ht hts ε hε
  exact Kα.heatKernel_pair_tendsto_of_mem_interior hS Kβ p q hs ht
    (Kβ.mem_interior_times hS q ht (Kα.lim.times_subset hs) hts) hts hε

/-- **IC-112's `openTimes` premise is automatic** (label P; R-A35): under `Setting`, every chart
time `t < s` of `Kβ`, with `s` a chart time of `Kα`, lies in `Kβ.lim.openTimes`. -/
theorem ConvergenceChart.mem_openTimes {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J) (q : Kβ.lim.Carrier) {s t : ℝ} (hs : s ∈ Kα.lim.times)
    (ht : t ∈ Kβ.lim.times) (hts : t < s) : t ∈ Kβ.lim.openTimes :=
  ⟨ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
    (Kβ.mem_interior_times hS q ht (Kα.lim.times_subset hs) hts))⟩

end SmoothConvergence

end Bamler.MetricFlow
