/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.PotentialCutoffEnergy
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Actual fourth-gradient energy under a two-dimensional chart

The chart is a diffeomorphism between its actual domain and image manifolds;
these may be open submanifolds. Upper metric control gives the derivative
factor, and lower metric control gives the volume factor. The resulting
energy bound is derived, rather than supplied as a chart hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space N] [SigmaCompactSpace N] in
/-- An upper pullback metric bound controls the actual source gradient. -/
theorem gradient_comp_sq_le_of_metric_upper
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {φ : M → N} {u : N → ℝ} {x : M}
    (hφ : MDifferentiableAt I J φ x) (hu : MDifferentiableAt J 𝓘(ℝ, ℝ) u (φ x))
    {P : ℝ} (hP : 0 ≤ P) (hmetric : ∀ v, h.inner (φ x) (mfderiv I J φ x v)
      (mfderiv I J φ x v) ≤ P * g.inner x v v) :
    normGradSqFun g (u ∘ φ) x ≤ P * normGradSqFun h u (φ x) := by
  let W := gradientFun g (u ∘ φ) x
  let V := gradientFun h u (φ x)
  have hp : g.inner x W W = h.inner (φ x) V (mfderiv I J φ x W) := by
    rw [inner_gradientFun, mvfderiv_comp_apply x hu hφ W, ← inner_gradientFun]
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq h (φ x) V
    (mfderiv I J φ x W)
  rw [← hp] at hcs
  have hm := mul_le_mul_of_nonneg_left (hmetric W)
    (metric_inner_self_nonneg h (φ x) V)
  have hw := metric_inner_self_nonneg g x W
  have hv := mul_nonneg hP (metric_inner_self_nonneg h (φ x) V)
  change g.inner x W W ≤ P * h.inner (φ x) V V
  nlinarith

omit [J.Boundaryless] in
/-- In dimension two, upper chart-metric constant `P` and inverse lower
constant `Q` give the actual fourth-gradient energy factor `P² Q`.
For `m Id ≤ φ*g ≤ P Id`, take `Q = m⁻¹`. -/
theorem lintegral_fourth_gradient_comp_le_of_chart_metric_bounds
    (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (φ : M ≃ₘ⟮I, J⟯ N) {u : N → ℝ} (hu : MDifferentiable J 𝓘(ℝ, ℝ) u)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hlower : ∀ x v, g.inner x v v ≤ Q *
      h.inner (φ x) (mfderiv I J φ x v) (mfderiv I J φ x v))
    (hupper : ∀ x v, h.inner (φ x) (mfderiv I J φ x v)
      (mfderiv I J φ x v) ≤ P * g.inner x v v) :
    (∫⁻ x, ENNReal.ofReal (normGradSqFun g (u ∘ φ) x ^ 2)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal (P ^ 2 * Q) *
        ∫⁻ y, ENNReal.ofReal (normGradSqFun h u y ^ 2)
          ∂riemannianVolumeMeasure (I := J) (M := N) h := by
  let q := Diffeomorph.pullbackMetricCross h φ
  have hm := volumeMeasure_restrict_le q g hQ MeasurableSet.univ
    (fun x _ v => by simpa only [q, Diffeomorph.pullbackMetricCross_inner] using hlower x v)
  simp only [Measure.restrict_univ, hdim, Real.sqrt_sq hQ.le] at hm
  have hpoint (x : M) : ENNReal.ofReal (normGradSqFun g (u ∘ φ) x ^ 2) ≤
      ENNReal.ofReal (P ^ 2) * ENNReal.ofReal (normGradSqFun h u (φ x) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := gradient_comp_sq_le_of_metric_upper g h
      (φ.contMDiff.mdifferentiable (by simp) x) (hu (φ x)) hP (hupper x)
    have hh' := (sq_le_sq₀ (metric_inner_self_nonneg g x _)
      (mul_nonneg hP (metric_inner_self_nonneg h (φ x) _))).mpr hh
    change normGradSqFun g (u ∘ φ) x ^ 2 ≤ (P * normGradSqFun h u (φ x)) ^ 2 at hh'
    simpa only [mul_pow] using hh'
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (P ^ 2) * ENNReal.ofReal (normGradSqFun h u (φ x) ^ 2)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := lintegral_mono hpoint
    _ ≤ ∫⁻ x, ENNReal.ofReal (P ^ 2) * ENNReal.ofReal (normGradSqFun h u (φ x) ^ 2)
        ∂(ENNReal.ofReal Q • riemannianVolumeMeasure (I := I) (M := M) q) :=
      lintegral_mono' hm (fun _ => le_rfl)
    _ = _ := by
      have hφ : MeasurableEmbedding (φ.symm : N → M) :=
        φ.symm.toHomeomorph.measurableEmbedding
      rw [lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        riemannianVolumeMeasure_pullback_cross h φ,
        hφ.lintegral_map]
      simp only [φ.apply_symm_apply, smul_eq_mul, ENNReal.ofReal_mul (sq_nonneg P)]
      ring

end RicciFlow.Analysis.Manifold
