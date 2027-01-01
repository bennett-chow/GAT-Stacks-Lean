/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct

/-!
# Shifting the one-chart bounds of Definition 9.20 to nearby centres and times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4.
`ChartFlow.Bounds c r α` (`SmoothConvergenceLocalLimit`) are the bounds of Definition 9.20 in one
chart at scale `r`: a Ricci flow on `[t - r², t + r²]`, a relatively compact ball `B_{g_t}(y, r)`,
`|Rm| ≤ r⁻²` on it over the window, and `|B_{g_t}(y, r/2)| ≥ α`. The proof of Lemma 9.23 chooses
its radii depending only on the constants of Definition 9.20, not on the sequence. This file shows
that the bounds move to every nearby centre and time at a smaller scale, with constants depending
only on `(n, r, α)` and not on the chart flow: the uniform stage bounds of route A′ to the domain
clause of Theorem 9.21 (scout S-DOM, lane L-SH; Air consumes the statement in UC-H, the stage
bounds of the chart realization of Lemma 9.23).

## Main results

- `ChartFlow.Bounds.riemannianBallOf_shift_subset` (label P): **balls about nearby centres at
  times of the window stay in the base ball.** If `d_{g_t}(y, z) < ρ` and `ρ Λ ≤ r - ρ`,
  `Λ = distortionFactor n`, then `B_{g_s}(z, ρ) ⊆ B_{g_t}(y, r)` for every time `s` of the window
  (distance distortion `Bounds.riemannianBallOf_subset` and the triangle inequality).
- `ChartFlow.Bounds.riemannianVolumeMeasure_le_of_subset` (label P): **volumes at two times of the
  window are comparable on the base ball**, `|A|_{g_t} ≤ √(exp(4n²)ⁿ) |A|_{g_s}` for open
  `A ⊆ B_{g_t}(y, r)` (the pointwise metric comparison `metric_inner_le_of_curvDerivNorm_le` and
  DifferentialGeometry's `riemannianVolumeMeasure_apply_le_of_inner_le`).
- `ChartFlow.exists_bounds_shift` (label P; S-DOM's probe statement verbatim): **for `n ≥ 1` and
  `r, α > 0` there are `r' ∈ (0, r]` and `α' > 0`, depending only on `(n, r, α)`, such that
  `Bounds r α` at `(y, t)` gives `Bounds r' α'` at every `(z, s)` with `d_{g_t}(y, z) < r'` and
  `|s - t| ≤ r'²`.** Here `r' = r/(8Λ)`. The window and the curvature bound restrict; relative
  compactness comes from the ball inclusion; the volume floor comes from the local Bishop–Gromov
  inequality at the base time (`allCentre_volume_of_isCompact_closure`, between `B(y, r/2)` and
  `B(z, r'/(2Λ))`), the volume comparison from `t` to `s`, and `B_{g_t}(z, r'/(2Λ)) ⊆
  B_{g_s}(z, r'/2)`.
- `ChartFlow.eq_of_mem_riemannianBallOf_zero` (label P): in dimension `0` a ball lies in its
  centre (a point at finite distance lies in the connected component of the centre, which is a
  point).
- `ChartFlow.exists_bounds_shift_zero` (label P): the statement in dimension `0`, with `r' = r/2`
  and `α' = α`: the only admissible centre is the base point, the balls of positive radius about
  it coincide, and the metric does not depend on time.
- `ChartFlow.exists_bounds_shift_all` (label P): the statement for every `n`, without `0 < n`.

## Labels

All labels are P under the ledger legend (the project notes): these are generic facts of
Riemannian geometry along a Ricci flow, supporting the uniformity of Definition 9.20's scale in
Lemma 9.23; they are not statements of the paper, and no condition (K) is introduced.
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal

noncomputable section

universe u

namespace Bamler.MetricFlow.SmoothConvergence.ChartFlow

/-! ### Ball inclusion and volume comparison within the window -/

section Window

variable {n : ℕ} {c : ChartFlow.{u} n} {r α : ℝ}

/-- **Balls about nearby centres at times of the window lie in the base ball** (label P). For a
chart flow with the bounds of Definition 9.20 at scale `r`, a centre `z` with `d_{g_t}(y, z) < ρ`,
`ρ ≥ 0` with `ρ Λ ≤ r - ρ` (`Λ = distortionFactor n`) and a time `s` of the window
`[t - r², t + r²]`: `B_{g_s}(z, ρ) ⊆ B_{g_t}(y, r)`. -/
theorem Bounds.riemannianBallOf_shift_subset (hb : c.Bounds r α) (hr : 0 < r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ * distortionFactor n ≤ r - ρ) {z : c.Carrier}
    (hz : z ∈ riemannianBallOf (c.metric c.time) c.point ρ) {s : ℝ}
    (hs : s ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2)) :
    riemannianBallOf (c.metric s) z ρ ⊆ riemannianBallOf (c.metric c.time) c.point r := by
  have hΛ := distortionFactor_pos n
  have hsub : riemannianBallOf (c.metric c.time) z (r - ρ) ⊆
      riemannianBallOf (c.metric c.time) c.point r :=
    riemannianBallOf_subset_of_edist_le _ hρ0 (by nlinarith) (by linarith) (le_of_lt hz)
  exact (riemannianBallOf_mono _ _ ((le_div_iff₀ hΛ).2 hρ)).trans
    ((hb.riemannianBallOf_subset hr (c.time_mem_Icc r) hs z hsub).trans hsub)

/-- **Volumes at two times of the window are comparable on the base ball** (label P). For a chart
flow with the bounds of Definition 9.20 at scale `r`, a time `s` of the window and an open
`A ⊆ B_{g_t}(y, r)`: `|A|_{g_t} ≤ √(exp(4n²)ⁿ) |A|_{g_s}`. -/
theorem Bounds.riemannianVolumeMeasure_le_of_subset (hb : c.Bounds r α) (hr : 0 < r) {s : ℝ}
    (hs : s ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2)) {A : Set c.Carrier} (hA : IsOpen A)
    (hAsub : A ⊆ riemannianBallOf (c.metric c.time) c.point r) :
    riemannianVolumeMeasure (𝓡 n) c.Carrier (c.metric c.time) A ≤
      ENNReal.ofReal (Real.sqrt (Real.exp (4 * (n : ℝ) ^ 2) ^ n)) *
        riemannianVolumeMeasure (𝓡 n) c.Carrier (c.metric s) A := by
  let : MeasurableSpace c.Carrier := borel c.Carrier
  have : BorelSpace c.Carrier := ⟨rfl⟩
  have h12 : c.time - r ^ 2 < c.time + r ^ 2 := by nlinarith [pow_pos hr 2]
  have hQ : 2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2 * (r ^ 2)⁻¹) *
      (c.time + r ^ 2 - (c.time - r ^ 2)) = 4 * (n : ℝ) ^ 2 := by
    rw [finrank_euclideanSpace_fin]
    calc 2 * ((n : ℝ) ^ 2 * (r ^ 2)⁻¹) * (c.time + r ^ 2 - (c.time - r ^ 2))
        = 4 * (n : ℝ) ^ 2 * (r ^ 2 * (r ^ 2)⁻¹) := by ring
      _ = 4 * (n : ℝ) ^ 2 := by rw [mul_inv_cancel₀ (pow_pos hr 2).ne', mul_one]
  have h := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le (c.metric s)
    (c.metric c.time) (Real.exp_pos (4 * (n : ℝ) ^ 2)) hA.measurableSet fun x hx v => by
      have hx' := ChartCutoff.metric_inner_le_of_curvDerivNorm_le c.metric hb.isRicciFlowOn h12
        subset_rfl (K := (r ^ 2)⁻¹) (fun σ hσ => hb.curvature σ hσ x (hAsub hx))
        (c.time_mem_Icc r) hs v
      rwa [hQ] at hx'
  rwa [finrank_euclideanSpace_fin] at h

end Window

/-! ### The shift in nonzero dimension -/

/-- **Shift of the one-chart bounds of Definition 9.20** (label P; scout S-DOM's probe statement,
route A′ to the domain clause of Theorem 9.21). For `n ≥ 1` and `r, α > 0` there are `r', α' > 0`
with `r' ≤ r`, depending only on `n, r, α`, such that the bounds at scale `r` at `(y, t)` give the
bounds at scale `r'` with volume `α'` at every `(z, s)` with `d_{g_t}(y, z) < r'` and
`|s - t| ≤ r'²`. The constants are uniform in the chart flow, hence in the subsequence in Lemma
9.23. Proof: `r' = r/(8Λ)`, `Λ = distortionFactor n`; the window and the curvature bound restrict,
`B_{g_s}(z, r') ⊆ B_{g_t}(y, r)` (`Bounds.riemannianBallOf_shift_subset`) gives relative
compactness, and the volume floor comes from the local Bishop–Gromov inequality at time `t`
(`allCentre_volume_of_isCompact_closure`) and the volume comparison from `t` to `s`
(`Bounds.riemannianVolumeMeasure_le_of_subset`). -/
theorem exists_bounds_shift {n : ℕ} (hn : 0 < n) {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ α' : ℝ, 0 < α' ∧ ∀ c : ChartFlow.{u} n, c.Bounds r α →
      ∀ z ∈ riemannianBallOf (c.metric c.time) c.point r',
        ∀ s ∈ Icc (c.time - r' ^ 2) (c.time + r' ^ 2),
          ({ c with point := z, time := s } : ChartFlow.{u} n).Bounds r' α' := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨hfin.symm ▸ hn.ne'⟩
  have hΛ1 : 1 ≤ distortionFactor n := one_le_distortionFactor n
  have hΛ : 0 < distortionFactor n := distortionFactor_pos n
  have hΛne : distortionFactor n ≠ 0 := hΛ.ne'
  set r' := r / (8 * distortionFactor n) with hr'def
  have hr'0 : 0 < r' := div_pos hr (mul_pos (by norm_num) hΛ)
  have hr'Λ : r' * distortionFactor n = r / 8 := by
    rw [hr'def, div_mul_eq_mul_div, mul_div_mul_right _ _ hΛne]
  have hr'8 : r' ≤ r / 8 := by nlinarith
  set a := r' / 2 / distortionFactor n with hadef
  have ha0 : 0 < a := div_pos (half_pos hr'0) hΛ
  have har : a ≤ r / 4 := by
    rw [hadef, div_le_iff₀ hΛ]
    nlinarith
  set V : ℝ → ℝ := modelVolume (-(r ^ 2)⁻¹) (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  have hV : ∀ t : ℝ, 0 < t → 0 < V t := fun t ht =>
    modelVolume_neg_pos (E := EuclideanSpace ℝ (Fin n)) (by positivity) ht
  set α₁ := α * (V (r / 8) / V (r / 2)) * (V a / V (r / 4))
  set Q := Real.sqrt (Real.exp (4 * (n : ℝ) ^ 2) ^ n)
  have hQ : 0 < Q := Real.sqrt_pos.2 (pow_pos (Real.exp_pos _) n)
  have hα₁ : 0 < α * (V (r / 8) / V (r / 2)) * (V a / V (r / 4)) := by
    have := hV (r / 8) (by positivity)
    have := hV (r / 2) (by positivity)
    have := hV a ha0
    have := hV (r / 4) (by positivity)
    positivity
  refine ⟨r', hr'0, by linarith, α₁ / Q, div_pos hα₁ hQ, fun c hb z hz s hs => ?_⟩
  have hr'r : r' ^ 2 ≤ r ^ 2 / 64 := by
    have : r' ^ 2 ≤ (r / 8) ^ 2 := pow_le_pow_left₀ hr'0.le hr'8 2
    linarith
  have hsw : s ∈ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
    ⟨by nlinarith [hs.1, sq_nonneg r], by nlinarith [hs.2, sq_nonneg r]⟩
  have hwin : Icc (s - r' ^ 2) (s + r' ^ 2) ⊆ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
    fun σ hσ => ⟨by nlinarith [hs.1, hσ.1, sq_nonneg r], by nlinarith [hs.2, hσ.2, sq_nonneg r]⟩
  have hball : riemannianBallOf (c.metric s) z r' ⊆
      riemannianBallOf (c.metric c.time) c.point r :=
    hb.riemannianBallOf_shift_subset hr hr'0.le (by linarith) hz hsw
  refine ⟨hb.isRicciFlowOn.mono hwin,
    hb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hball),
    fun σ hσ w hw => (hb.curvature σ (hwin hσ) w (hball hw)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hr'0.le (by linarith) 2)), ?_⟩
  -- the volume floor
  have hhalf : riemannianBallOf (c.metric s) z (r' / 2) ⊆
      riemannianBallOf (c.metric c.time) c.point r :=
    (riemannianBallOf_mono _ _ (by linarith)).trans hball
  have hA : riemannianBallOf (c.metric c.time) z a ⊆ riemannianBallOf (c.metric s) z (r' / 2) :=
    hb.riemannianBallOf_subset hr hsw (c.time_mem_Icc r) z hhalf
  have hz8 : z ∈ riemannianClosedBallOf (c.metric c.time) c.point (r / 8) :=
    le_of_lt (lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hr'8))
  have hBG : ENNReal.ofReal α₁ ≤
      riemannianVolumeMeasure (𝓡 n) c.Carrier (c.metric c.time)
        (riemannianBallOf (c.metric c.time) z a) :=
    allCentre_volume_of_isCompact_closure (c.metric c.time) c.point (C := (r ^ 2)⁻¹)
      (by positivity) hα.le ha0 har hb.isCompact_closure
      (fun x hx => hb.curvature c.time (c.time_mem_Icc r) x hx) hb.volume z hz8
  have hcmp := hb.riemannianVolumeMeasure_le_of_subset hr hsw (isOpen_riemannianBallOf _ _ _)
    (hA.trans hhalf)
  change ENNReal.ofReal (α₁ / Q) ≤ riemannianVolumeMeasure (𝓡 n) c.Carrier (c.metric s)
    (riemannianBallOf (c.metric s) z (r' / 2))
  rw [ENNReal.ofReal_div_of_pos hQ]
  exact ENNReal.div_le_of_le_mul' (hBG.trans (hcmp.trans (mul_le_mul_right (measure_mono hA) _)))

/-! ### Dimension `0` -/

/-- **In dimension `0` a ball lies in its centre** (label P): a point at finite distance from `x`
lies in the connected component of `x` (DifferentialGeometry's `edistOf_ball_subset_connCompOpen`),
which is a point on a manifold modelled on `ℝ⁰` (`subsingleton_connectedComponentOpen_of_fin_zero`).
-/
theorem eq_of_mem_riemannianBallOf_zero (c : ChartFlow.{u} 0) (w : ℝ) {x z : c.Carrier} {ρ : ℝ}
    (hz : z ∈ riemannianBallOf (c.metric w) x ρ) : z = x := by
  have h := Geometry.Metric.edistOf_ball_subset_connCompOpen (c.metric w) x ρ hz
  have := subsingleton_connectedComponentOpen_of_fin_zero x
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨z, h⟩ : connectedComponentOpen (I := 𝓡 0) x) (connectedComponentPoint x))

/-- **The shift of the bounds of Definition 9.20 in dimension `0`** (label P), with `r' = r/2` and
`α' = α`: by `eq_of_mem_riemannianBallOf_zero` the only centre is the base point and every ball of
positive radius about it is the same set, and the metric does not depend on time
(`metric_eq_of_subsingleton`), so the volume bound transfers unchanged. -/
theorem exists_bounds_shift_zero {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ α' : ℝ, 0 < α' ∧ ∀ c : ChartFlow.{u} 0, c.Bounds r α →
      ∀ z ∈ riemannianBallOf (c.metric c.time) c.point r',
        ∀ s ∈ Icc (c.time - r' ^ 2) (c.time + r' ^ 2),
          ({ c with point := z, time := s } : ChartFlow.{u} 0).Bounds r' α' := by
  have := subsingleton_euclideanSpace_of_eq_zero (n := 0) rfl
  refine ⟨r / 2, by positivity, by linarith, α, hα, fun c hb z hz s hs => ?_⟩
  obtain rfl := eq_of_mem_riemannianBallOf_zero c c.time hz
  have hmet : c.metric s = c.metric c.time := metric_eq_of_subsingleton _ _
  have hwin : Icc (s - (r / 2) ^ 2) (s + (r / 2) ^ 2) ⊆ Icc (c.time - r ^ 2) (c.time + r ^ 2) :=
    fun σ hσ => ⟨by nlinarith [hs.1, hσ.1, sq_nonneg r], by nlinarith [hs.2, hσ.2, sq_nonneg r]⟩
  have hball : riemannianBallOf (c.metric s) c.point (r / 2) ⊆
      riemannianBallOf (c.metric c.time) c.point r := by
    rw [hmet]
    exact riemannianBallOf_mono _ _ (by linarith)
  refine ⟨hb.isRicciFlowOn.mono hwin,
    hb.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hball),
    fun σ hσ w hw => (hb.curvature σ (hwin hσ) w (hball hw)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)), ?_⟩
  have hsub : riemannianBallOf (c.metric c.time) c.point (r / 2) ⊆
      riemannianBallOf (c.metric s) c.point (r / 2 / 2) := fun w hw => by
    obtain rfl := eq_of_mem_riemannianBallOf_zero c c.time hw
    change riemannianEDistOf (c.metric s) c.point c.point < ENNReal.ofReal (r / 2 / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  change ENNReal.ofReal α ≤ riemannianVolumeMeasure (𝓡 0) c.Carrier (c.metric s)
    (riemannianBallOf (c.metric s) c.point (r / 2 / 2))
  rw [hmet] at hsub ⊢
  exact hb.volume.trans (measure_mono hsub)

/-- **The shift of the bounds of Definition 9.20 in every dimension** (label P): the statement of
`exists_bounds_shift` without `0 < n` (`exists_bounds_shift_zero` for `n = 0`). -/
theorem exists_bounds_shift_all {n : ℕ} {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ ∃ α' : ℝ, 0 < α' ∧ ∀ c : ChartFlow.{u} n, c.Bounds r α →
      ∀ z ∈ riemannianBallOf (c.metric c.time) c.point r',
        ∀ s ∈ Icc (c.time - r' ^ 2) (c.time + r' ^ 2),
          ({ c with point := z, time := s } : ChartFlow.{u} n).Bounds r' α' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exists_bounds_shift_zero hr hα
  · exact exists_bounds_shift hn hr hα

end Bamler.MetricFlow.SmoothConvergence.ChartFlow

end
