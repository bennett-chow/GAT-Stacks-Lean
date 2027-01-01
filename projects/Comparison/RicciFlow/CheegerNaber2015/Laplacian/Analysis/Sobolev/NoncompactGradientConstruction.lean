/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactWeakGradient
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactMetricLimit
import DifferentialGeometry.Analysis.Sobolev.WithBoundary.Intrinsic.EquivalenceReverse
import DifferentialGeometry.Analysis.Integration.L2Convergence

/-! Constructed weak gradients from intrinsic metric Cauchy data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
private theorem abs_sqrt_inner_sub_le (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  have hsym : Real.sqrt (g.inner x (w - v) (w - v)) =
      Real.sqrt (g.inner x (v - w) (v - w)) := by
    have heq : w - v = (-1 : ℝ) • (v - w) := by simp
    rw [heq, Geometry.Riemannian.sqrt_inner_smul]
    norm_num
  have hv := Geometry.Riemannian.sqrt_inner_add_le g x (v - w) w
  have hw := Geometry.Riemannian.sqrt_inner_add_le g x (w - v) v
  rw [sub_add_cancel] at hv hw
  rw [hsym] at hw
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A genuine scalar L2 limit and summable metric Cauchy gradients produce a
canonical intrinsic weak gradient with finite metric L2 energy. The manifold
need not be compact and its total volume need not be finite. -/
theorem exists_weak_gradient_of_summable_metric_steps [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : ℕ → M → ℝ} {u : M → ℝ}
    (V : ℕ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hf : ∀ n, MemLp (f n) 2 (riemannianVolumeMeasure I M g))
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hweak : ∀ n, HasWeakRiemannianGradLp g (f n) (fun x => V n x))
    (hV : ∀ n, MemLp (fun x => Real.sqrt (g.inner x (V n x) (V n x))) 2
      (riemannianVolumeMeasure I M g))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hsum : (∑' n, eLpNorm (fun x => Real.sqrt
      (g.inner x (V (n + 1) x - V n x) (V (n + 1) x - V n x))) 2
      (riemannianVolumeMeasure I M g)) ≠ ⊤)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hbound : ∀ n, ∀ᶠ m in atTop, eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - V m x) (V n x - V m x))) 2
      (riemannianVolumeMeasure I M g) ≤ r n) :
    ∃ G : ∀ x : M, TangentSpace I x, HasWeakRiemannianGradLp g u (fun x => G x) ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (V n x - G x) (V n x - G x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  have hVV (n m : ℕ) : AEStronglyMeasurable
      (fun x => Real.sqrt (g.inner x (V n x - V m x) (V n x - V m x))) μ := by
    have h := Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g (V n - V m) (V n - V m))
    exact h.aestronglyMeasurable
  obtain ⟨G, hpoint, hmetric⟩ := exists_metricL2_limit_of_summable_steps_noncompact
    g (fun n x => V n x) hVV hsum hr hbound
  have hG : AEStronglyMeasurable (fun x => Real.sqrt (g.inner x (G x) (G x))) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hV n).aestronglyMeasurable)
    filter_upwards [hpoint] with x hx
    have hc : Continuous (fun v : TangentSpace I x => Real.sqrt (g.inner x v v)) :=
      Real.continuous_sqrt.comp ((g.inner x).continuous.clm_apply continuous_id)
    exact (hc.tendsto _).comp hx
  have hnorm : Tendsto (fun n => eLpNorm
      (fun x => Real.sqrt (g.inner x (V n x) (V n x)) -
        Real.sqrt (g.inner x (G x) (G x))) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmetric
      (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hV n).aestronglyMeasurable.sub hG)
    filter_upwards with x
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using
      abs_sqrt_inner_sub_le g x (V n x) (G x)
  have hGmem : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2 μ :=
    Lp.memLp_of_cauchy_tendsto (by norm_num : (1 : ℝ≥0∞) ≤ 2) hV _ hnorm
  exact ⟨G, HasWeakRiemannianGradLp.of_metricL2_limit_noncompact
    V hf hu hweak hpoint hscalar hmetric, hGmem, hmetric⟩
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
