import IndexTheory.Analysis.BundleGaussianResidual

/-! # Spatial regularity and the cutoff commutator of a bundle Gaussian polynomial -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- The finite bundle Gaussian polynomial retains the spatial regularity of
its energy and coefficients at every fixed time. -/
theorem contMDiffAt_bundleGaussianPolynomial (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ y, V y) (N : ℕ) (t : ℝ) {q : M} {m : WithTop ℕ∞}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) m e q)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) m (T% (a k)) q) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) m (T% (bundleGaussianPolynomial d e a N t)) q := by
  have hw : ContMDiffAt I 𝓘(ℝ, ℝ) m
      (fun y => (4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e y / (2 * t))) q :=
    contMDiffAt_const.mul (Real.contDiff_exp.contMDiff.contMDiffAt.comp q
      (he.neg.div_const (2 * t)))
  exact hw.smul_section (ContMDiffAt.sum_section fun k hk =>
    contMDiffAt_const.smul_section (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))

/-- Multiplying a finite bundle Gaussian polynomial by a spatial cutoff adds
exactly the gradient and scalar-Laplacian commutators to its heat residual. -/
theorem bundleGaussianPolynomial_cutoff_residual
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) (e χ : M → ℝ)
    (a : ℕ → ∀ y, V y) (N : ℕ) {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e q)
    (hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 χ q)
    (ha : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a k)) q)
    {t : ℝ} (ht : 0 < t) :
    deriv (fun s => χ q • bundleGaussianPolynomial d e a N s q) t -
        (rawBundleConnLap g cov (fun y => χ y • bundleGaussianPolynomial d e a N t y) q -
          K q (χ q • bundleGaussianPolynomial d e a N t q)) =
      χ q • (deriv (fun s => bundleGaussianPolynomial d e a N s q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q))) -
        (2 : ℝ) • cov (bundleGaussianPolynomial d e a N t) q (gradientFun g χ q) -
        laplacian (LeviCivita g) g χ q • bundleGaussianPolynomial d e a N t q := by
  rw [deriv_fun_const_smul (χ q) (hasDerivAt_bundleGaussianPolynomial d e a N q ht).differentiableAt,
    rawBundleConnLap_smul g cov hχ (contMDiffAt_bundleGaussianPolynomial d e a N t he ha),
    map_smul]
  module

end DifferentialGeometry.Analysis.HeatEquation
