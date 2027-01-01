/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarCaptureSubseqSplit
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity

/-! # The `C²` curvature margin of one atlas-form chart

Bamler II, Theorem 9.21(a) (smooth convergence `ψ_n^* g^n → g^∞`), as used in Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4804–4806 (`|Rm| ≤ s''⁻²` from `|Rm| ≤ s'⁻²`,
`s'' < s'`).

`convergenceChartCurvatureMargin` proves `ConvergenceChartCurvatureMarginStatement`
(`RegularStarCaptureSubseqSplit.lean`, the child (Rm) of the subsequence-form capture).

*Proof.*

* `sqrt_normSq_metricRm04At_le_sharp_of_metricDerivNorm_le`: if `h` is `δ`-close to `g` in `C²`
  (in the `g`-norms, `δ ≤ 1/2`), then
  `|Rm_h|_h ≤ (1 - δ)⁻² (|Rm_g|_g + n² δ (|Rm_g|_g + 360))`. The `C⁰` closeness gives
  `(1 - δ) g ≤ h ≤ (1 - δ)⁻¹ g` (`metric_quadForm_equiv_of_metricDerivNorm_le`), so
  `|T|_h ≤ (1 - δ)⁻² |T|_g` for `(0,4)`-tensors (`sqrt_normSq0S_le_of_metric_equiv` with
  `C = (1 - δ)⁻¹`), and `|Rm_h - Rm_g|_g ≤ n² δ (|Rm_g|_g + 360)`
  (`metricRm04_difference_norm_le_of_metricDerivNorm_le`).
* `exists_sharp_margin_delta`: the factor tends to `c` as `δ → 0`, so some `δ ∈ (0, 1/2]` makes
  it `< c'`.
* `ConvergenceChart.metric_tendsto` at order `2` and this `δ`, and naturality of `|Rm|` under the
  local diffeomorphisms `toCarrier n` (`curvDerivNorm_localPullMetric`). If `c < 0` the
  hypothesis forces the piece to be empty.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

section Sharp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- **`C⁰`-closeness gives a quadratic-form comparison**: if `|h - g|_g ≤ δ < 1` at `x`, then
`(1 - δ) g ≤ h ≤ (1 - δ)⁻¹ g` on `T_x M`, in the form of `sqrt_normSq0S_le_of_metric_equiv` with
`C = (1 - δ)⁻¹`. -/
theorem metric_quadForm_equiv_of_metricDerivNorm_le
    (g h : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (hδ : δ < 1)
    (h0 : metricDerivNorm 0 h g g x ≤ δ) (v : TangentSpace I x) :
    (1 - δ)⁻¹⁻¹ * g.inner x v v ≤ h.inner x v v ∧
      h.inner x v v ≤ (1 - δ)⁻¹ * g.inner x v v := by
  have hg : 0 ≤ g.inner x v v := DifferentialGeometry.metric_inner_self_nonneg g x v
  have hd := metricDifference_abs_le h g g x v v
  rw [mul_assoc, Real.mul_self_sqrt hg] at hd
  have hd' : |h.inner x v v - g.inner x v v| ≤ δ * g.inner x v v :=
    hd.trans (mul_le_mul_of_nonneg_right h0 hg)
  have h1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 ≤ δ := (Real.sqrt_nonneg _).trans h0
  rw [inv_inv]
  obtain ⟨hl, hr⟩ := abs_le.1 hd'
  refine ⟨by nlinarith, ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right hr h1.le, mul_nonneg (mul_nonneg hδ0 hδ0) hg]

/-- **The sharp curvature perturbation bound**: if `h` is `δ`-close to `g` in `C²` at `x`
(`g`-norms, `δ ≤ 1/2`), then `|Rm_h|_h ≤ (1 - δ)⁻² (|Rm_g|_g + n² δ (|Rm_g|_g + 360))`. Unlike
`sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le` (factor `4`), the factor tends to `1` as
`δ → 0`. -/
theorem sqrt_normSq_metricRm04At_le_sharp_of_metricDerivNorm_le
    (g h : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a h g g x ≤ δ) :
    Real.sqrt (normSq0S h x 4 (metricRm04At h x)) ≤
      ((1 - δ)⁻¹) ^ 2 * (Real.sqrt (normSq0S g x 4 (metricRm04At g x)) +
        (Module.finrank ℝ E : ℝ) ^ 2 * δ *
          (Real.sqrt (normSq0S g x 4 (metricRm04At g x)) + 360)) := by
  have hδ1 : δ < 1 := by linarith
  have hC : (1 : ℝ) ≤ (1 - δ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by
    linarith [(Real.sqrt_nonneg _).trans (hjet 0 (by norm_num))])
  have hnorm := sqrt_normSq0S_le_of_metric_equiv g h x 4 hC
    (metric_quadForm_equiv_of_metricDerivNorm_le g h x hδ1 (hjet 0 (by norm_num)))
    (metricRm04At h x)
  have hsq : Real.sqrt (((1 - δ)⁻¹) ^ 4) = ((1 - δ)⁻¹) ^ 2 := by
    rw [show ((1 - δ)⁻¹) ^ 4 = (((1 - δ)⁻¹) ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq] at hnorm
  have htri := DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le g x 4
    (metricRm04At h x - metricRm04At g x) (metricRm04At g x)
  rw [sub_add_cancel] at htri
  have hdiff := metricRm04_difference_norm_le_of_metricDerivNorm_le g h x hδ hjet
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact htri.trans ((add_le_add hdiff le_rfl).trans_eq (add_comm _ _))

end Sharp

/-- **A margin `δ`**: for `c < c'` and any `N`, some `δ ∈ (0, 1/2]` has
`(1 - δ)⁻² (c + N δ (c + 360)) < c'` (the left side tends to `c` as `δ → 0`). -/
theorem exists_sharp_margin_delta {c c' : ℝ} (hcc' : c < c') (N : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ((1 - δ)⁻¹) ^ 2 * (c + N * δ * (c + 360)) < c' := by
  have hcont : ContinuousAt (fun δ : ℝ => ((1 - δ)⁻¹) ^ 2 * (c + N * δ * (c + 360))) 0 := by
    fun_prop (disch := norm_num)
  have hlim : Tendsto (fun δ : ℝ => ((1 - δ)⁻¹) ^ 2 * (c + N * δ * (c + 360))) (𝓝 0) (𝓝 c) := by
    convert hcont.tendsto using 2
    norm_num
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      δ ≤ 1 / 2 ∧ ((1 - δ)⁻¹) ^ 2 * (c + N * δ * (c + 360)) < c' :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
      (hlim.eventually (eventually_lt_nhds hcc'))
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  exact ⟨δ, h3, h1, h2⟩

/-- **(Rm) The `C²` curvature margin of one atlas-form chart**: if `|Rm_{g^∞}| ≤ c` on a compact
chart piece `Q × [α, β]` and `c < c'`, then eventually `|Rm_{g^n}| ∘ ψ_n ≤ c'` there. -/
theorem convergenceChartCurvatureMargin : ConvergenceChartCurvatureMarginStatement.{u} := by
  intro I P A C J K Q hQ α β hαβ c c' hcc' hc
  by_cases hc0 : 0 ≤ c
  swap
  · refine Eventually.of_forall fun n s hs p hp => ?_
    exact absurd ((Real.sqrt_nonneg _).trans (hc s hs p hp)) hc0
  obtain ⟨δ, hδ, hδhalf, hδc⟩ := exists_sharp_margin_delta hcc'
    ((Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) : ℝ) ^ 2)
  filter_upwards [K.metric_tendsto Q hQ α β hαβ 2 δ hδ] with n hn
  obtain ⟨hloc, hclose⟩ := hn
  intro s hs p hp
  rw [← curvDerivNorm_localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc 0 p]
  have hjet : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k (localPullMetric ((K.chart n).metric s)
      (K.toCarrier n) hloc) (K.lim.metric s) (K.lim.metric s) p ≤ δ := fun k hk =>
    (derivNorm_le_sup hQ hk _ _ _ hp).trans (hclose s hs).le
  have hpert := sqrt_normSq_metricRm04At_le_sharp_of_metricDerivNorm_le (K.lim.metric s)
    (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p hδhalf hjet
  have hcy := hc s hs p hp
  change Real.sqrt (normSq0S (K.lim.metric s) p 4 (metricRm04 (K.lim.metric s) p)) ≤ c at hcy
  rw [metricRm04_apply] at hcy
  change Real.sqrt (normSq0S (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p 4
    (metricRm04 (localPullMetric ((K.chart n).metric s) (K.toCarrier n) hloc) p)) ≤ _
  rw [metricRm04_apply]
  refine hpert.trans (le_trans ?_ hδc.le)
  have hN : 0 ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)) : ℝ) ^ 2 * δ :=
    mul_nonneg (by positivity) hδ.le
  refine mul_le_mul_of_nonneg_left (add_le_add hcy (mul_le_mul_of_nonneg_left ?_ hN))
    (by positivity)
  linarith

end RicciFlow.Bamler.Structure
