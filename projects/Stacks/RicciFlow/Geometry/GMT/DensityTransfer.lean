/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Transferring the density bound to the support

Source: "Monotonicity under integral curvature bounds",
<https://ricciflow.org/threetheorems/geometric-measure-theory/power-error.html>,
sections "Can an integral sheet thin out to density zero?" and "Transfer the
almost-everywhere bound to the support".

Let `μ` be a measure on a metric space, `m > 0` the dimension, `ω > 0` the volume of the unit
`m`-ball and `p > m` the curvature exponent. Put `α = 1 - m/p > 0`. The density ratio at `x`
is `μ(B_t(x))/(ω t^m)`, and `Θ(x)` denotes its limit as `t ↓ 0`. In the theorems below only
`Θ` at the base point `x` is required to be this limit; at other centres `y`, `Θ(y)` is any
nonnegative value satisfying the per-centre bound. This file proves:

* `corrected_limit_le`: if `A ≥ 0`, the corrected ratio `g(t) = A(t)^{1/p} + C t^α` is
  nondecreasing on `(0, R]` and `A(t) → a` as `t ↓ 0`, then `a^{1/p} ≤ g(t)` for `0 < t ≤ R`;
* `density_upper_semicontinuous`: the per-centre bound
  `(ω Θ(y))^{1/p} ≤ (μ(B_t(y))/t^m)^{1/p} + C t^α` for centres `y` near `x` and `0 < t ≤ b₀`
  makes `Θ` upper semicontinuous at `x`. The proof chooses `b` with
  `μ(B_b(x))/(ω b^m) < Θ(x) + η` and `C b^α < η`, then `t` slightly below `b`, and uses
  `B_t(y) ⊂ B_b(x)` when `dist(y, x) < b - t`;
* `one_le_density_of_frequently`: hence if every neighbourhood of `x` contains a point `y`
  with `Θ(y) ≥ 1`, then `Θ(x) ≥ 1`. On the page this hypothesis comes from integrality (points
  of positive integer density have full weight, and every neighbourhood of a support point has
  positive weight); that input is assumed here, not derived.

The per-centre bound is taken as a hypothesis. On the page it is the consequence of the
power-corrected monotonicity formula (compare `corrected_limit_le`, applied with
`A(t) = μ(B_t(y))/t^m` and `a = ω Θ(y)`); the monotonicity formula itself, which needs the
first variation and the `L^p` bound on the mean curvature, is not formalized here.
-/

namespace RicciFlow.Geometry.GMT.DensityTransfer

open Filter Topology Metric MeasureTheory

/-- The limit at zero of the corrected ratio is below each of its values. If `A ≥ 0`,
`A(t) → a` as `t ↓ 0` and `t ↦ A(t)^{1/p} + C t^α` is nondecreasing on `(0, R]`, then
`a^{1/p} ≤ A(t)^{1/p} + C t^α` for `0 < t ≤ R`. -/
theorem corrected_limit_le : ∀ (A : ℝ → ℝ) (a p C α R : ℝ), 0 < p → 0 < α → 0 < R →
    (∀ t, 0 < t → 0 ≤ A t) → MonotoneOn (fun t => A t ^ (1 / p) + C * t ^ α) (Set.Ioc 0 R) →
    Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds a) →
    ∀ t, 0 < t → t ≤ R → a ^ (1 / p) ≤ A t ^ (1 / p) + C * t ^ α := by
  intro A a p C α R hp hα _ hA hmono hlim t ht htR
  have hpow : Tendsto (fun s : ℝ => s ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hroot : Tendsto (fun s => A s ^ (1 / p)) (𝓝[>] 0) (𝓝 (a ^ (1 / p))) :=
    hlim.rpow_const (Or.inr (by positivity))
  have hg : Tendsto (fun s => A s ^ (1 / p) + C * s ^ α) (𝓝[>] 0)
      (𝓝 (a ^ (1 / p))) := by
    simpa using hroot.add (hpow.const_mul C)
  refine le_of_tendsto hg ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact hmono ⟨hs.1, hs.2.le.trans htR⟩ ⟨ht, htR⟩ hs.2.le

/-- Upper semicontinuity of the density, in `ε`-`δ` form, from the per-centre bound
`(ω Θ(y))^{1/p} ≤ (μ(B_t(y))/t^m)^{1/p} + C t^{1 - m/p}` for `dist(y, x) < b₀` and
`0 < t ≤ b₀`. Choose `b` with `μ(B_b(x))/(ω b^m) < Θ(x) + η` and `C b^α < η`, then `t < b`
with `μ(B_b(x))/t^m < ω (Θ(x) + η)`. For `dist(y, x) < b - t` we have `B_t(y) ⊂ B_b(x)`, so
`(ω Θ(y))^{1/p} ≤ (ω (Θ(x) + η))^{1/p} + η`; letting `η → 0` gives the claim. -/
theorem density_upper_semicontinuous : ∀ {X : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Θ : X → ℝ) (x : X) (m p ω C b₀ : ℝ), 0 < m → m < p →
    0 < ω → 0 < b₀ → (∀ y, 0 ≤ Θ y) → μ (Metric.closedBall x (2 * b₀)) ≠ ⊤ →
    (∀ y, dist y x < b₀ → ∀ t, 0 < t → t ≤ b₀ → (ω * Θ y) ^ (1 / p) ≤
      ((μ (Metric.closedBall y t)).toReal / t ^ m) ^ (1 / p) + C * t ^ (1 - m / p)) →
    Filter.Tendsto (fun t => (μ (Metric.closedBall x t)).toReal / (ω * t ^ m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Θ x)) →
    ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ y, dist y x < δ → Θ y ≤ Θ x + ε := by
  intro X _ _ μ Θ x m p ω C b₀ hm hmp hω hb₀ hΘ hfin hbound hlim ε hε
  have hp : 0 < p := hm.trans hmp
  set α := 1 - m / p with hαdef
  have hα : 0 < α := by
    rw [hαdef, sub_pos, div_lt_one hp]; exact hmp
  -- Step 1: choose `η > 0` with `φ(η) < Θ(x) + ε`.
  set φ : ℝ → ℝ := fun η => ((ω * (Θ x + η)) ^ (1 / p) + η) ^ p / ω with hφ
  have hφc : ContinuousAt φ 0 := by
    refine ContinuousAt.div_const ?_ ω
    refine ContinuousAt.rpow_const ?_ (Or.inr hp.le)
    refine ContinuousAt.add ?_ continuousAt_id
    refine ContinuousAt.rpow_const ?_ (Or.inr (by positivity))
    exact continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  have hφ0 : φ 0 = Θ x := by
    have h0 : 0 ≤ ω * Θ x := mul_nonneg hω.le (hΘ x)
    simp only [hφ, add_zero]
    rw [one_div, Real.rpow_inv_rpow h0 hp.ne']
    field_simp
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    (hφc.tendsto.eventually (gt_mem_nhds (show φ 0 < Θ x + ε by rw [hφ0]; linarith)))
  set η := r / 2 with hηdef
  have hη : 0 < η := by positivity
  have hφη : φ η < Θ x + ε := hr' (by rw [Real.dist_eq, sub_zero, abs_of_pos hη]; linarith)
  -- Step 2: choose the radius `b`.
  have hCpow : Tendsto (fun s : ℝ => C * s ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
    rw [Real.zero_rpow hα.ne'] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul C
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ b₀ ∧ C * s ^ α < η ∧
      (μ (closedBall x s)).toReal / (ω * s ^ m) < Θ x + η := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ b₀ := by
      filter_upwards [Ioo_mem_nhdsGT hb₀] with s hs
      exact hs.2.le
    exact h1.and ((hCpow.eventually (gt_mem_nhds hη)).and
      (hlim.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  set b := u / 2 with hbdef
  have hb : 0 < b := by have : (0 : ℝ) < u := hu; positivity
  have hbu : b < u := by have : (0 : ℝ) < u := hu; linarith
  obtain ⟨hbb₀, -, hratio⟩ := hsub ⟨hb, hbu⟩
  set M := (μ (closedBall x b)).toReal with hM
  have hMb : M / b ^ m < ω * (Θ x + η) := by
    have hbm : 0 < b ^ m := Real.rpow_pos_of_pos hb m
    rw [div_lt_iff₀ (by positivity)] at hratio
    rw [div_lt_iff₀ hbm]
    linarith
  -- Step 3: choose `t` slightly below `b`.
  have hfc : ContinuousAt (fun t : ℝ => M / t ^ m) b :=
    continuousAt_const.div (Real.continuousAt_rpow_const _ _ (Or.inl hb.ne'))
      (Real.rpow_pos_of_pos hb m).ne'
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.eventually_nhds_iff.1 (hfc.tendsto.eventually (gt_mem_nhds hMb))
  set δ := min b r₂ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδb : δ < b := by
    have := min_le_left b r₂; linarith
  set t := b - δ with htdef
  have ht : 0 < t := by linarith
  have htu : t < u := by linarith
  have hMt : M / t ^ m < ω * (Θ x + η) := hr₂' (by
    rw [Real.dist_eq, htdef, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    have := min_le_right b r₂; linarith)
  obtain ⟨-, hCt, -⟩ := hsub ⟨ht, htu⟩
  -- Step 4: compare balls and invert the root.
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hyb₀ : dist y x < b₀ := by linarith
  have h := hbound y hyb₀ t ht (by linarith)
  have hsubset : closedBall y t ⊆ closedBall x b := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x]
  have hfinb : μ (closedBall x b) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (closedBall_subset_closedBall (by linarith)))
  have hμ : (μ (closedBall y t)).toReal ≤ M :=
    ENNReal.toReal_mono hfinb (measure_mono hsubset)
  have htm : 0 < t ^ m := Real.rpow_pos_of_pos ht m
  have hroot : ((μ (closedBall y t)).toReal / t ^ m) ^ (1 / p) ≤ (ω * (Θ x + η)) ^ (1 / p) := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact ((div_le_div_iff_of_pos_right htm).2 hμ).trans hMt.le
  have hy0 : 0 ≤ ω * Θ y := mul_nonneg hω.le (hΘ y)
  have hkey : (ω * Θ y) ^ (1 / p) ≤ (ω * (Θ x + η)) ^ (1 / p) + η := by linarith
  have hpow := Real.rpow_le_rpow (by positivity) hkey hp.le
  rw [one_div, Real.rpow_inv_rpow hy0 hp.ne'] at hpow
  have hφη' : Θ y ≤ φ η := by
    simp only [hφ]
    rw [le_div_iff₀ hω, mul_comm, one_div]
    exact hpow
  linarith

/-- Integrality passes to accumulation points: under the hypotheses of
`density_upper_semicontinuous`, if every neighbourhood of `x` contains a point `y` with
`Θ(y) ≥ 1`, then `Θ(x) ≥ 1`. -/
theorem one_le_density_of_frequently : ∀ {X : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Θ : X → ℝ) (x : X) (m p ω C b₀ : ℝ), 0 < m → m < p →
    0 < ω → 0 < b₀ → (∀ y, 0 ≤ Θ y) → μ (Metric.closedBall x (2 * b₀)) ≠ ⊤ →
    (∀ y, dist y x < b₀ → ∀ t, 0 < t → t ≤ b₀ → (ω * Θ y) ^ (1 / p) ≤
      ((μ (Metric.closedBall y t)).toReal / t ^ m) ^ (1 / p) + C * t ^ (1 - m / p)) →
    Filter.Tendsto (fun t => (μ (Metric.closedBall x t)).toReal / (ω * t ^ m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Θ x)) →
    (∀ δ, 0 < δ → ∃ y, dist y x < δ ∧ 1 ≤ Θ y) → 1 ≤ Θ x := by
  intro X _ _ μ Θ x m p ω C b₀ hm hmp hω hb₀ hΘ hfin hbound hlim hfreq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := density_upper_semicontinuous μ Θ x m p ω C b₀ hm hmp hω hb₀ hΘ hfin
    hbound hlim ε hε
  obtain ⟨y, hy, hy1⟩ := hfreq δ hδ
  exact hy1.trans (hδ' y hy)

end RicciFlow.Geometry.GMT.DensityTransfer
