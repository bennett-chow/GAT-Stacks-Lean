import IndexTheory.Connection.ConnectionLaplacianScalarProduct
import DifferentialGeometry.Geometry.Operator.LaplacianExponential

/-! # Exponential weights for the connection Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The exact exponential product rule for the actual connection Laplacian.
This is the local identity used for Gaussian-weighted bundle parametrices. -/
theorem rawBundleConnLap_exp_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {φ : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 φ x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) :
    rawBundleConnLap g cov (fun y => Real.exp (φ y) • σ y) x =
      Real.exp (φ x) • (rawBundleConnLap g cov σ x +
        (2 : ℝ) • cov σ x (gradientFun g φ x) +
        (laplacian (LeviCivita g) g φ x +
          g.inner x (gradientFun g φ x) (gradientFun g φ x)) • σ x) := by
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => Real.exp (φ y)) x :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp x hφ
  rw [rawBundleConnLap_smul g cov he hσ, laplacian_exp (LeviCivita g) g hφ,
    gradientFun_comp g Real.differentiable_exp.differentiableAt
      (hφ.mdifferentiableAt (by norm_num))]
  simp only [Real.deriv_exp, map_smul]
  module

end DifferentialGeometry.Geometry.Connection
