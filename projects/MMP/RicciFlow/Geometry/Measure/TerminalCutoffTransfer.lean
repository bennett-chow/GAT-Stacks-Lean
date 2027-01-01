/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.TerminalCoreSobolev
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Actual terminal physical measure and cutoff-energy limits

Fatou preserves common physical-volume domination. Fixed compactly supported
cutoffs retain their source-uniform energy bound, after which the cutoff index
may tend to infinity. No geometric cutoff construction is assumed to be proved.
-/

noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure Geometry.Operator CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Common domination of actual source volumes passes to the terminal volume. -/
theorem volume_measure_le_of_compact_c0_limit
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    (hg : ∀ K : Set M, IsCompact K → MetricCPConvergenceOn K 0 g g₀ gRef)
    (Ω : Measure M) (hdom : ∀ n, riemannianVolumeMeasure I M (g n) ≤ Ω) :
    riemannianVolumeMeasure I M g₀ ≤ Ω := by
  let μ := riemannianVolumeMeasure I M g₀
  let ρ (n : ℕ) (x : M) := ENNReal.ofReal (riemannianVolumeDensity g₀ (g n) x)
  have hρmeas (n : ℕ) : Measurable (ρ n) :=
    ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff g₀ (g n)).continuous.measurable
  have hρlim (x : M) : Tendsto (fun n => ρ n x) atTop (𝓝 1) := by
    have hnorm : Tendsto (fun n => metricDerivNorm 0 (g n) g₀ gRef x) atTop (𝓝 0) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := hg {x} isCompact_singleton ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hb := (derivNorm_le_sup isCompact_singleton (le_refl 0)
        (g n) g₀ gRef (mem_singleton x)).trans_lt (hN n hn)
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg (show 0 ≤ metricDerivNorm 0 (g n) g₀ gRef x from Real.sqrt_nonneg _)] using hb
    simpa only [ENNReal.ofReal_one, Function.comp_def, ρ] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_riemannianVolumeDensity_of_metricDerivNorm g g₀ gRef x hnorm)
  apply Measure.le_iff.mpr
  intro s hs
  have heq (n : ℕ) : (∫⁻ x in s, ρ n x ∂μ) = riemannianVolumeMeasure I M (g n) s := by
    rw [riemannianVolumeMeasure_eq_withDensity g₀ (g n), withDensity_apply _ hs]
  have hfat := lintegral_liminf_le (μ := μ.restrict s) (u := atTop) hρmeas
  have hliminf (x : M) : liminf (fun n => ρ n x) atTop = 1 := (hρlim x).liminf_eq
  simp only [hliminf, lintegral_one, Measure.restrict_apply_univ] at hfat
  apply hfat.trans
  calc
    liminf (fun n => ∫⁻ x in s, ρ n x ∂μ) atTop ≤ liminf (fun _ : ℕ => Ω s) atTop :=
      liminf_le_liminf (Eventually.of_forall (fun n => (heq n).le.trans (hdom n s)))
    _ = Ω s := liminf_const _

/-- Fixed-cutoff energy bounds pass before the cutoff-index limit, retaining
the actual terminal volume and its almost-everywhere convergence. -/
theorem ae_cutoffs_of_compact_c0_limit [I.Boundaryless]
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ gRef : SmoothRiemannianMetric I M)
    (hg : ∀ K : Set M, IsCompact K → MetricCPConvergenceOn K 0 g g₀ gRef)
    (Ω : Measure M) (hdom : ∀ n, riemannianVolumeMeasure I M (g n) ≤ Ω)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k))
    (hχlim : ∀ᵐ x ∂Ω, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hE : ∀ k n, (∫ x, (g n).inner x (gradFun (g n) (χ k) x)
      (gradFun (g n) (χ k) x) ∂riemannianVolumeMeasure I M (g n)) ≤ b k) :
    (∀ᵐ x ∂riemannianVolumeMeasure I M g₀,
      Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
    (∀ k, (∫ x, g₀.inner x (gradFun g₀ (χ k) x)
      (gradFun g₀ (χ k) x) ∂riemannianVolumeMeasure I M g₀) ≤ b k) ∧
    Tendsto (fun k => ∫ x, g₀.inner x (gradFun g₀ (χ k) x)
      (gradFun g₀ (χ k) x) ∂riemannianVolumeMeasure I M g₀) atTop (𝓝 0) := by
  have hμ := volume_measure_le_of_compact_c0_limit g g₀ gRef hg Ω hdom
  have hE₀ (k : ℕ) : (∫ x, g₀.inner x (gradFun g₀ (χ k) x)
      (gradFun g₀ (χ k) x) ∂riemannianVolumeMeasure I M g₀) ≤ b k :=
    le_of_tendsto (tendsto_integral_grad_energy_of_compact_c0 g g₀ gRef
      (hχ k).1 (hχ k).2 (hg (tsupport (χ k)) (hχ k).2))
        (Eventually.of_forall (hE k))
  refine ⟨ae_mono hμ hχlim, hE₀, ?_⟩
  exact squeeze_zero (fun k => integral_nonneg (fun x => metric_inner_self_nonneg g₀ x _))
    hE₀ hb

end DifferentialGeometry.Geometry.Measure
