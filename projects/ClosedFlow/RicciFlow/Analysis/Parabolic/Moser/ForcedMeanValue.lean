/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.GeometricMeanValue

/-! # Local mean value for a nonnegative field with bounded forcing -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Adding the nonnegative forcing bound gives an actual homogeneous
subsolution. The geometric mean value estimate retains the original closed
cylinder and requires no integrability assumption. -/
theorem geometric_forced_mean_value
    (q : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete q)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ C D H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ univ))
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x ≤
        C * u t x + D)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal (u b o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) (C * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (D + u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hs (t : ℝ) (ht : t ∈ Icc (b - 4 * r ^ 2) b) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) :=
    (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)).of_le (by simp)
  have he := geometric_local_mean_value q hc hn g o hr hscale hΛ hκ hθ hC0 hRic hg
    (fun t x => D + u t x) (fun _ _ => -C)
    ((contMDiffOn_const.add hu).mono (prod_mono_right (subset_univ _)))
    (fun t ht x hx => add_nonneg hD (hu0 t ht x hx)) hlower hupper
    (fun _ _ _ _ => by simpa only [abs_neg, abs_of_nonneg hC0] using (le_refl C))
    (by
      intro t ht x hx
      have hs' := hs t (Ioo_subset_Icc_self ht)
      rw [deriv_const_add, laplacian_add_const (LeviCivita (g t)) (g t) D
        (Filter.Eventually.of_forall (hs'.mdifferentiable (by norm_num)))
        ((gradientFun_contMDiffAt_one (g t) hs'.contMDiffAt).mdifferentiableAt one_ne_zero)]
      have hDC := mul_le_mul_of_nonneg_right hC hD
      nlinarith only [hheat t ht x hx, hDC]) hvol
  exact (ENNReal.ofReal_le_ofReal (by linarith : u b o ≤ D + u b o)).trans he

end RicciFlow.Analysis.Parabolic
