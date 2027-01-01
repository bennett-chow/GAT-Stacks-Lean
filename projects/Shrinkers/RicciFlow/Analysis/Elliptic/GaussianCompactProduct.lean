/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.VarianceProduct
import RicciFlow.Analysis.Elliptic.NormalizedRicciPoincare
import RicciFlow.Analysis.Gaussian.PoincareFiniteEnergy
import RicciFlow.Geometry.Operator.Gradient.EuclideanNorm
import RicciFlow.Geometry.Operator.ProductSlices
import RicciFlow.Geometry.Manifold.ParameterDerivatives

/-! # Poincare on a Gaussian product with a compact positive-Ricci factor -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry ProbabilityTheory Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Laplacian
variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Actual product Poincare with constant max(c^2,1/kappa), using a dilated
Gaussian and normalized Riemannian volume on the compact positive-Ricci factor.
Only full gradient integrability is required; both component energies are derived. -/
theorem variance_gaussian_product_le_gradient_of_ricci_lower_bound
    (h : SmoothRiemannianMetric J N) {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0)
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {f : V × N → ℝ} (hf : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ f)
    (hL : MemLp f 2 (((stdGaussian V).map (fun x => c • x)).prod
      (((riemannianVolumeMeasure J N h) Set.univ)⁻¹ • riemannianVolumeMeasure J N h)))
    (hE : Integrable (normGradSqFun ((euclideanMetric (E := V)).prod h) f)
      (((stdGaussian V).map (fun x => c • x)).prod
        (((riemannianVolumeMeasure J N h) Set.univ)⁻¹ • riemannianVolumeMeasure J N h))) :
    let μ := (stdGaussian V).map (fun x => c • x)
    let vol := riemannianVolumeMeasure J N h
    let ν := (vol Set.univ)⁻¹ • vol
    variance f (μ.prod ν) ≤ max (c ^ 2) κ⁻¹ *
      ∫ q, normGradSqFun ((euclideanMetric (E := V)).prod h) f q ∂μ.prod ν := by
  let μ := (stdGaussian V).map (fun x => c • x)
  let vol := riemannianVolumeMeasure J N h
  let : IsFiniteMeasure vol := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let ν := (vol Set.univ)⁻¹ • vol
  let η := μ.prod ν
  let g := (euclideanMetric (E := V)).prod h
  let A (q : V × N) := ‖fderiv ℝ (fun x => f (x, q.2)) q.1‖ ^ 2
  let B (q : V × N) := normGradSqFun h (fun y => f (q.1, y)) q.2
  have hs (q : V × N) : normGradSqFun g f q = A q + B q := by
    rw [normGradSqFun_product_slices _ _ (hf.mdifferentiable (by simp) q),
      normGradSqFun_euclidean_eq_fderiv_sq]
  have hAc : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact ((hf.contMDiffAt.fderiv_fst (m := 0) (by simp)).continuousAt.norm.pow 2)
  have hAi : Integrable A η := hE.mono' hAc.aestronglyMeasurable
    (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hs]
      exact le_add_of_nonneg_right (normGradSqFun_nonneg h _ _))
  have hBi : Integrable B η := (hE.sub hAi).congr (Eventually.of_forall fun q => by
    change normGradSqFun g f q - A q = B q
    rw [hs]
    ring)
  have hVert : (∫ x, variance (fun y => f (x, y)) ν ∂μ) ≤ κ⁻¹ * ∫ q, B q ∂η := by
    have hp (x : V) : variance (fun y => f (x, y)) ν ≤ κ⁻¹ * ∫ y, B (x, y) ∂ν := by
      have hh := curvature_mul_variance_le_gradient_normalized_volume h hκ hRic
        (f := fun y => f (x, y))
        (hf.comp ((contMDiff_const (c := x)).prodMk contMDiff_id))
      change κ * variance (fun y => f (x, y)) ν ≤ ∫ y, B (x, y) ∂ν at hh
      exact (le_inv_mul_iff₀ hκ).mpr hh
    have hh := integral_mono (integrable_variance_prod_right hL)
      (hBi.integral_prod_left.const_mul κ⁻¹) hp
    rwa [integral_const_mul, ← integral_prod _ hBi] at hh
  have hHor : (∫ y, variance (fun x => f (x, y)) μ ∂ν) ≤ c ^ 2 * ∫ q, A q ∂η := by
    have hswap : MemLp (fun q : N × V => f (q.2, q.1)) 2 (ν.prod μ) :=
      hL.comp_measurePreserving Measure.measurePreserving_swap
    have hp : ∀ᵐ y ∂ν, variance (fun x => f (x, y)) μ ≤ c ^ 2 * ∫ x, A (x, y) ∂μ := by
      filter_upwards [hL.aestronglyMeasurable.prodMk_right,
        hL.integrable_sq.prod_left_ae, hAi.prod_left_ae] with y hm hs hi
      have hfy : ContDiff ℝ 2 (fun x : V => f (x, y)) :=
        (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.of_le (by simp)
      exact RicciFlow.Analysis.Gaussian.gaussian_variance_le_map_smul_of_memLp hfy hc
        ((memLp_two_iff_integrable_sq hm).mpr hs) hi
    have hh := integral_mono_ae (integrable_variance_prod_right hswap)
      (hAi.integral_prod_right.const_mul (c ^ 2)) hp
    rwa [integral_const_mul, ← integral_prod_symm _ hAi] at hh
  have hA0 : 0 ≤ ∫ q, A q ∂η := integral_nonneg fun q => sq_nonneg _
  have hB0 : 0 ≤ ∫ q, B q ∂η := integral_nonneg fun q => normGradSqFun_nonneg h _ _
  have henergy : (∫ q, normGradSqFun g f q ∂η) = (∫ q, A q ∂η) + ∫ q, B q ∂η := by
    simp_rw [hs]
    exact integral_add hAi hBi
  change variance f η ≤ max (c ^ 2) κ⁻¹ * ∫ q, normGradSqFun g f q ∂η
  calc
    variance f η ≤ (∫ x, variance (fun y => f (x, y)) ν ∂μ) +
        ∫ y, variance (fun x => f (x, y)) μ ∂ν := variance_prod_le_integral_variance_add hL
    _ ≤ κ⁻¹ * (∫ q, B q ∂η) + c ^ 2 * (∫ q, A q ∂η) := add_le_add hVert hHor
    _ ≤ max (c ^ 2) κ⁻¹ * (∫ q, B q ∂η) +
        max (c ^ 2) κ⁻¹ * (∫ q, A q ∂η) := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB0)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0)
    _ = _ := by rw [henergy]; ring


/-- When the Gaussian variance is at most 1/kappa, the same intrinsic product
satisfies kappa times the square integral <= gradient energy for mean-zero tests. -/
theorem curvature_mul_integral_sq_le_gradient_gaussian_product_mean_zero
    (h : SmoothRiemannianMetric J N) {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0)
    (hbalance : κ * c ^ 2 ≤ 1)
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {f : V × N → ℝ} (hf : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ f) :
    let μ := (stdGaussian V).map (fun x => c • x)
    let vol := riemannianVolumeMeasure J N h
    let η := μ.prod ((vol Set.univ)⁻¹ • vol)
    MemLp f 2 η →
    Integrable (normGradSqFun ((euclideanMetric (E := V)).prod h) f) η →
    (∫ q, f q ∂η) = 0 →
    κ * (∫ q, f q ^ 2 ∂η) ≤
      ∫ q, normGradSqFun ((euclideanMetric (E := V)).prod h) f q ∂η := by
  intro μ vol η hL hE hmean
  have hp := variance_gaussian_product_le_gradient_of_ricci_lower_bound h hκ hc hRic hf hL hE
  have hscale : c ^ 2 ≤ κ⁻¹ := by
    calc
      c ^ 2 = κ⁻¹ * (κ * c ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
      _ ≤ κ⁻¹ * 1 := mul_le_mul_of_nonneg_left hbalance (inv_pos.mpr hκ).le
      _ = κ⁻¹ := mul_one _
  change variance f η ≤ max (c ^ 2) κ⁻¹ * _ at hp
  rw [max_eq_right hscale, variance_of_integral_eq_zero hL.aemeasurable hmean] at hp
  exact (le_inv_mul_iff₀ hκ).mp hp

end DifferentialGeometry.Analysis.Laplacian
