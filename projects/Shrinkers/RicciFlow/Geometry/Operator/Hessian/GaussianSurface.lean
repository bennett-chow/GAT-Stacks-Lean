/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.GaussianCompactProduct
import RicciFlow.Geometry.Operator.Hessian.SurfaceProduct

/-!
# Hessian coercivity on a Gaussian product with a compact surface

The Gaussian variance and the positive surface Ricci bound produce the Poincare
inequality used on the horizontal derivatives. Only their means, and the full
finite gradient and Hessian energies, are supplied by the caller.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Operator

variable {V F K N : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On a Gaussian Euclidean product with a compact connected surface, the Hessian
energy bounds `κ` times the gradient energy when the horizontal means vanish,
`Ric ≥ κ h`, and the Gaussian variance is at most `κ⁻¹`. The function itself need
not be supplied as an `L²` function. -/
theorem integral_hessian_coercivity_gaussian_surface
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0) (hbalance : κ * c ^ 2 ≤ 1)
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {u : V × N → ℝ} (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ V) :
    let μ := (stdGaussian V).map (fun x => c • x)
    let vol := riemannianVolumeMeasure J N h
    let η := μ.prod ((vol Set.univ)⁻¹ • vol)
    let g := (euclideanMetric (E := V)).prod h
    (∀ i, (∫ q, mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0) ∂η) = 0) →
    Integrable (normGradSqFun g u) η →
    Integrable (fun q => DifferentialGeometry.Tensor0SBundle.normSq0S g q 2
      (DifferentialGeometry.Geometry.Connection.hessTensorAt g u q)) η →
    κ * (∫ q, normGradSqFun g u q ∂η) ≤
      ∫ q, DifferentialGeometry.Tensor0SBundle.normSq0S g q 2
        (DifferentialGeometry.Geometry.Connection.hessTensorAt g u q) ∂η := by
  intro μ vol η g hmean hE hH
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; norm_num⟩
  let : IsFiniteMeasure vol := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : vol.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  let ρ := (vol Set.univ)⁻¹ • μ
  let : IsFiniteMeasure ρ := by
    constructor
    change ((vol Set.univ)⁻¹ • μ) Set.univ < ⊤
    rw [Measure.smul_apply, measure_univ (μ := μ), smul_eq_mul, mul_one]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (NeZero.ne (vol Set.univ)))
  have hη : ρ.prod vol = η := by
    dsimp only [ρ, η]
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
  have hP (f : V × N → ℝ) (hf : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ f)
      (hfL : MemLp f 2 (ρ.prod vol)) (hfE : Integrable (normGradSqFun g f) (ρ.prod vol))
      (hfm : (∫ q, f q ∂ρ.prod vol) = 0) :
      κ * (∫ q, f q ^ 2 ∂ρ.prod vol) ≤ ∫ q, normGradSqFun g f q ∂ρ.prod vol := by
    have hp := curvature_mul_integral_sq_le_gradient_gaussian_product_mean_zero
      h hκ hc hbalance hRic hf
    change MemLp f 2 η → Integrable (normGradSqFun g f) η → (∫ q, f q ∂η) = 0 →
      κ * (∫ q, f q ^ 2 ∂η) ≤ ∫ q, normGradSqFun g f q ∂η at hp
    rw [← hη] at hp
    exact hp hfL hfE hfm
  have hη' : ρ.prod (riemannianVolumeMeasure J N h) = η := hη
  have hh := integral_hessian_coercivity_of_product_poincare h hdim ρ hRic hP hu B
    (by simpa only [hη'] using hmean) (by simpa only [hη'] using hE)
    (by simpa only [hη'] using hH)
  simpa only [hη'] using hh

end DifferentialGeometry.Geometry.Operator
