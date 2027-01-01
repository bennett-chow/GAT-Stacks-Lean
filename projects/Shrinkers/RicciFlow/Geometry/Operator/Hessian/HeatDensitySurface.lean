/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GaussianSurface
import RicciFlow.Analysis.Gaussian.CompactProductDensity
import RicciFlow.Analysis.Gaussian.HeatKernel

/-!
# Surface Hessian coercivity against the actual product heat density

The measure is canonical Riemannian volume, weighted by the Euclidean heat
kernel at time tau and the reciprocal compact-factor volume. The Gaussian
probability, its exact variance 2 tau, and the volume identification are derived.
Only horizontal mean cancellation and finite full gradient/Hessian energies
remain as function hypotheses. There is no L2 premise on the function itself.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open RicciFlow.Analysis.Gaussian
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.Geometry.Operator
variable {F K N : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem hessian_coercivity_with_borel
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0) (hbalance : κ * c ^ 2 ≤ 1)
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {u : V × N → ℝ} (hu : ContMDiff (𝓘(ℝ, V).prod J) 𝓘(ℝ) ∞ u)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ V) :
    let vol := riemannianVolumeMeasure J N h
    let η := ((stdGaussian V).map (fun x => c • x)).prod ((vol univ)⁻¹ • vol)
    let g := (euclideanMetric (E := V)).prod h
    (∀ i, (∫ q, mvfderiv (𝓘(ℝ, V).prod J) u q (B i, 0) ∂η) = 0) →
    Integrable (normGradSqFun g u) η →
    Integrable (fun q => normSq0S g q 2 (hessTensorAt g u q)) η →
    κ * (∫ q, normGradSqFun g u q ∂η) ≤
      ∫ q, normSq0S g q 2 (hessTensorAt g u q) ∂η := by
  rcases (inferInstance : BorelSpace V) with ⟨hm⟩
  cases hm
  exact integral_hessian_coercivity_gaussian_surface h hdim hκ hc hbalance hRic hu B

theorem integral_hessian_coercivity_heat_density_surface
    {n : ℕ} (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hbalance : κ * (2 * τ) ≤ 1)
    (hRic : ∀ y : N, ∀ W : TangentSpace J y,
      κ * h.inner y W W ≤ ricciTensor h y W W)
    {u : EuclideanSpace ℝ (Fin n) × N → ℝ}
    (hu : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J) 𝓘(ℝ) ∞ u)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n))) :
    let vol := riemannianVolumeMeasure J N h
    let g := (euclideanMetric (E := EuclideanSpace ℝ (Fin n))).prod h
    let k := fun q : EuclideanSpace ℝ (Fin n) × N => heatKernel τ q.1 / (vol univ).toReal
    let μ := riemannianVolumeMeasure (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
      (EuclideanSpace ℝ (Fin n) × N) g
    (∀ i, (∫ q, mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J) u q (B i, 0) * k q ∂μ) = 0) →
    Integrable (fun q => normGradSqFun g u q * k q) μ →
    Integrable (fun q => normSq0S g q 2 (hessTensorAt g u q) * k q) μ →
    κ * (∫ q, normGradSqFun g u q * k q ∂μ) ≤
      ∫ q, normSq0S g q 2 (hessTensorAt g u q) * k q ∂μ := by
  intro vol g k μ hmean hE hH
  let v : ℝ≥0 := ⟨2 * τ, by positivity⟩
  have hv : v ≠ 0 := by
    intro he
    have he' := congrArg (fun x : ℝ≥0 => (x : ℝ)) he
    change 2 * τ = 0 at he'
    linarith
  have hc : Real.sqrt (2 * τ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb : κ * Real.sqrt (2 * τ) ^ 2 ≤ 1 := by
    rwa [Real.sq_sqrt (by positivity)]
  let η := ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
    (fun x => Real.sqrt (2 * τ) • x)).prod ((vol univ)⁻¹ • vol)
  have hk (q : EuclideanSpace ℝ (Fin n) × N) :
      euclideanGaussianDensity (v : ℝ) q.1 / (vol univ).toReal = k q := by
    change euclideanGaussianDensity (2 * τ) q.1 / (vol univ).toReal =
      heatKernel τ q.1 / (vol univ).toReal
    rw [euclideanGaussianDensity_two_time_eq_heatKernel hτ]
  have hi (f : EuclideanSpace ℝ (Fin n) × N → ℝ) :
      Integrable f η ↔ Integrable (fun q => f q * k q) μ := by
    have hb := integrable_gaussian_product_iff_weighted_riemannian h v hv f
    change Integrable f η ↔ Integrable
      (fun q => (euclideanGaussianDensity (v : ℝ) q.1 / (vol univ).toReal) • f q) μ at hb
    simpa only [hk, smul_eq_mul, mul_comm] using hb
  have he (f : EuclideanSpace ℝ (Fin n) × N → ℝ) :
      (∫ q, f q ∂η) = ∫ q, f q * k q ∂μ := by
    have hb := integral_gaussian_product_eq_weighted_riemannian h v hv f
    change (∫ q, f q ∂η) = ∫ q,
      (euclideanGaussianDensity (v : ℝ) q.1 / (vol univ).toReal) • f q ∂μ at hb
    simpa only [hk, smul_eq_mul, mul_comm] using hb
  have hm : ∀ i, (∫ q, mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod J)
      u q (B i, 0) ∂η) = 0 := by
    intro i
    rw [he]
    exact hmean i
  have hh := hessian_coercivity_with_borel h hdim hκ hc hb hRic hu B hm
    ((hi _).mpr hE) ((hi _).mpr hH)
  change κ * (∫ q, normGradSqFun g u q ∂η) ≤
    ∫ q, normSq0S g q 2 (hessTensorAt g u q) ∂η at hh
  simpa only [he] using hh

end DifferentialGeometry.Geometry.Operator
