/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Operator.GradientPerturbation
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.Riemannian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing compact-core Sobolev inequalities to the actual terminal metric

Compact C0 convergence controls the actual volume density and canonical gradient
energy on the test support. Dominated convergence then passes the physical
integrals, and the same fixed Sobolev constants survive the limit.
-/

noncomputable section
open Set Filter Manifold MeasureTheory Bundle
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure Geometry.Operator CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [hI : I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem norm_tendsto_uniformly_on_compact
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (hg : MetricCPConvergenceOn K 0 g g₀ gRef) :
    TendstoUniformlyOn (fun n x => metricDerivNorm 0 (g n) g₀ gRef x)
      (fun _ => 0) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hg ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  have hb := (derivNorm_le_sup hK (le_refl 0) (g n) g₀ gRef hx).trans_lt (hN n hn)
  simpa only [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (show 0 ≤ metricDerivNorm 0 (g n) g₀ gRef x from Real.sqrt_nonneg _)] using hb

omit [I.Boundaryless] in
private theorem integral_tendsto_of_common_compact_support
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (hg : MetricCPConvergenceOn K 0 g g₀ gRef)
    (F : ℕ → M → ℝ) (f B : M → ℝ) (hF : ∀ n, Continuous (F n))
    (hFzero : ∀ n x, x ∉ K → F n x = 0) (hfzero : ∀ x, x ∉ K → f x = 0)
    (hB : ∀ x, 0 ≤ B x) (hBi : Integrable B (riemannianVolumeMeasure I M g₀))
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ ≤ B x)
    (hlim : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂riemannianVolumeMeasure I M (g n)) atTop
      (𝓝 (∫ x, f x ∂riemannianVolumeMeasure I M g₀)) := by
  let ρ (n : ℕ) (x : M) := riemannianVolumeDensity g₀ (g n) x
  let C : ℝ := Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hρ (n : ℕ) : Continuous (ρ n) := (riemannianVolumeDensity_contMDiff g₀ (g n)).continuous
  have hρbound : ∀ᶠ n in atTop, ∀ x ∈ K, ρ n x ≤ C := by
    filter_upwards [hg.eventually_quadratic_bounds hK (by norm_num : (0 : ℝ) < 1)] with n hn
    intro x hx
    apply riemannianVolumeDensity_le_of_inner_le g₀ (g n) (by norm_num) x
    intro v
    simpa only [one_add_one_eq_two] using (hn x hx v).2
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂riemannianVolumeMeasure I M g₀,
      ‖ρ n x * F n x‖ ≤ C * B x := by
    filter_upwards [hbound, hρbound] with n hn hρn
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (riemannianVolumeDensity_pos g₀ (g n) x)]
      exact mul_le_mul (hρn x hx) (hn x hx) (norm_nonneg _) hC
    · rw [hFzero n x hx, mul_zero, norm_zero]
      exact mul_nonneg hC (hB x)
  have hpoint : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀,
      Tendsto (fun n => ρ n x * F n x) atTop (𝓝 (f x)) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · have hρlim := tendsto_riemannianVolumeDensity_of_metricDerivNorm g g₀ gRef x
        ((norm_tendsto_uniformly_on_compact g g₀ gRef hK hg).tendsto_at hx)
      simpa only [one_mul] using hρlim.mul (hlim x hx)
    · simp only [hFzero _ x hx, hfzero x hx, mul_zero]
      exact tendsto_const_nhds
  have hi := tendsto_integral_filter_of_dominated_convergence (fun x => C * B x)
    (Eventually.of_forall (fun n => ((hρ n).mul (hF n)).aestronglyMeasurable))
    hdom (hBi.const_mul C) hpoint
  have heq (n : ℕ) : (∫ x, F n x ∂riemannianVolumeMeasure I M (g n)) =
      ∫ x, ρ n x * F n x ∂riemannianVolumeMeasure I M g₀ :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g₀ (g n) (F n)
  exact hi.congr (fun n => (heq n).symm)

omit hI in
/-- Compact-support power integrals converge in the actual varying physical
volumes under the pinned compact C0 metric convergence predicate. -/
theorem tendsto_integral_rpow_abs_of_compact_c0
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hg : MetricCPConvergenceOn (tsupport f) 0 g g₀ gRef)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => ∫ x, Real.rpow |f x| p ∂riemannianVolumeMeasure I M (g n))
      atTop (𝓝 (∫ x, Real.rpow |f x| p ∂riemannianVolumeMeasure I M g₀)) := by
  let B (x : M) := Real.rpow |f x| p
  have hB : Continuous B := (Real.continuous_rpow_const hp.le).comp hf.continuous.abs
  have hBpos (x : M) : 0 ≤ B x := Real.rpow_nonneg (abs_nonneg _) _
  have hzero (x : M) (hx : x ∉ tsupport f) : B x = 0 := by
    dsimp only [B]
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact Real.zero_rpow hp.ne'
  have hBc : HasCompactSupport B := HasCompactSupport.of_support_subset_isCompact hfc
    (fun x hx => by by_contra h; exact hx (hzero x h))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g₀
  exact integral_tendsto_of_common_compact_support g g₀ gRef hfc hg
    (fun _ => B) B B (fun _ => hB) (fun _ => hzero) hzero hBpos
    (hB.integrable_of_hasCompactSupport hBc)
    (Eventually.of_forall (fun _ x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hBpos x)]))
    (fun _ _ => tendsto_const_nhds)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem gradient_energy_tendsto
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M)
    (hg : Tendsto (fun n => metricDerivNorm 0 (g n) g₀ g₀ x) atTop (𝓝 0)) :
    Tendsto (fun n => (g n).inner x (gradFun (g n) f x) (gradFun (g n) f x)) atTop
      (𝓝 (g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x))) := by
  let a (n : ℕ) := metricDerivNorm 0 (g n) g₀ g₀ x
  have hsmall : ∀ᶠ n in atTop, a n < 1 := hg.eventually (gt_mem_nhds zero_lt_one)
  have hb : ∀ᶠ n in atTop,
      |(g n).inner x (gradFun (g n) f x) (gradFun (g n) f x) -
        g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)| ≤
        a n / (1 - a n) * g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x) :=
    hsmall.mono (fun n hn => abs_inner_gradFun_sub_le_of_metricDerivNorm g₀ (g n) f x
      (a n) hn le_rfl)
  have ha : Tendsto a atTop (𝓝 0) := hg
  have hlim : Tendsto (fun n => a n / (1 - a n) *
      g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)) atTop (𝓝 0) := by
    simpa only [Pi.div_apply, sub_zero, zero_div, zero_mul] using
      (ha.div (tendsto_const_nhds.sub ha) (by norm_num : (1 : ℝ) - 0 ≠ 0)).mul_const
        (g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using
    squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) hb hlim

/-- Canonical gradient energies converge in the actual varying physical volume
on the test's compact support. -/
theorem tendsto_integral_grad_energy_of_compact_c0
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hg : MetricCPConvergenceOn (tsupport f) 0 g g₀ gRef) :
    Tendsto (fun n => ∫ x, (g n).inner x (gradFun (g n) f x) (gradFun (g n) f x)
      ∂riemannianVolumeMeasure I M (g n)) atTop
      (𝓝 (∫ x, g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)
        ∂riemannianVolumeMeasure I M g₀)) := by
  let energy (h : SmoothRiemannianMetric I M) (x : M) :=
    h.inner x (gradFun h f x) (gradFun h f x)
  have hc (h : SmoothRiemannianMetric I M) : Continuous (energy h) :=
    TangentBundle.continuous_g_inner_of_smooth_sections h (gradG h ⟨f, hf⟩) (gradG h ⟨f, hf⟩)
  have hpos (h : SmoothRiemannianMetric I M) (x : M) : 0 ≤ energy h x :=
    metric_inner_self_nonneg h x _
  have hz (h : SmoothRiemannianMetric I M) (x : M) (hx : x ∉ tsupport f) : energy h x = 0 := by
    have hv : gradFun h f x = 0 := by
      by_contra hne
      exact hx (support_gradFun_subset h f hne)
    dsimp only [energy]
    rw [hv]
    simp only [map_zero]
  have hcs : HasCompactSupport (energy g₀) := HasCompactSupport.of_support_subset_isCompact hfc
    (fun x hx => by by_contra h; exact hx (hz g₀ x h))
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g₀
  have hbound : ∀ᶠ n in atTop, ∀ x ∈ tsupport f, ‖energy (g n) x‖ ≤ 2 * energy g₀ x := by
    filter_upwards [hg.eventually_quadratic_bounds hfc (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos (g n) x)]
    apply inner_gradFun_le_of_metric_lower_bound g₀ (g n) f x 2
    intro v
    have hh := (hn x hx v).1
    linarith
  apply integral_tendsto_of_common_compact_support g g₀ gRef hfc hg
    (fun n => energy (g n)) (energy g₀) (fun x => 2 * energy g₀ x)
    (fun n => hc (g n)) (fun n => hz (g n)) (hz g₀)
    (fun x => mul_nonneg (by norm_num) (hpos g₀ x))
    (((hc g₀).integrable_of_hasCompactSupport hcs).const_mul 2) hbound
  intro x hx
  exact gradient_energy_tendsto g g₀ f x
    ((norm_tendsto_uniformly_on_compact g g₀ g₀ hfc (hg.change_reference hfc g₀)).tendsto_at hx)

/-- The same compact-core Sobolev constants pass to the actual terminal metric
under literal compact C0 convergence of the source metrics. -/
theorem core_sobolev_of_compact_c0_limit
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    (hg : ∀ K : Set M, IsCompact K → MetricCPConvergenceOn K 0 g g₀ gRef)
    {S q : ℝ} (hq : 1 < q)
    (hSob : ∀ n (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂riemannianVolumeMeasure I M (g n))
        (1 / q) ≤ S * ((∫ x, (g n).inner x (gradFun (g n) f x) (gradFun (g n) f x)
          ∂riemannianVolumeMeasure I M (g n)) +
          ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M (g n))) :
    ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      Real.rpow (∫ x, Real.rpow |f x| (2 * q) ∂riemannianVolumeMeasure I M g₀)
        (1 / q) ≤ S * ((∫ x, g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)
          ∂riemannianVolumeMeasure I M g₀) +
          ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M g₀) := by
  intro f hf hfc
  have hconv := hg (tsupport f) hfc
  have hp := tendsto_integral_rpow_abs_of_compact_c0 g g₀ gRef hf hfc hconv
    (by linarith : 0 < 2 * q)
  have hleft :=
    (Real.continuous_rpow_const (show 0 ≤ 1 / q by positivity)).continuousAt.tendsto.comp hp
  have he := tendsto_integral_grad_energy_of_compact_c0 g g₀ gRef hf hfc hconv
  have h₂ := tendsto_integral_rpow_abs_of_compact_c0 g g₀ gRef hf hfc hconv
    (by norm_num : (0 : ℝ) < 2)
  have hpow (x : M) : Real.rpow |f x| 2 = (f x) ^ 2 :=
    (Real.rpow_two |f x|).trans (sq_abs (f x))
  simp only [hpow] at h₂
  exact le_of_tendsto_of_tendsto hleft ((he.add h₂).const_mul S)
    (Eventually.of_forall (fun n => hSob n f hf hfc))

end DifferentialGeometry.Geometry.Measure
