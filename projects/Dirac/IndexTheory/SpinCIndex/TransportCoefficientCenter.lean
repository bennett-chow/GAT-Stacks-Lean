import IndexTheory.Analysis.BundleHeatCoefficientCoordinates

/-!
# Centre values of the actual supplied-frame transport recursion

These identities unfold the existing bundle coefficient construction. They
retain its connection, potential, charts, density and frame. No curvature
polynomial is substituted for a heat coefficient. The later spinor comparison
must identify these inputs with the original geometry.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V]

/-- The original leading coefficient agrees with the supplied source frame at
its centre when the actual normal-coordinate density is normalized to one. -/
theorem transportCoefficient_zero_center
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (p : M)
    (hΨ : Ψ p = 0) (hJ : J 0 = 1) :
    bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 p = T p a := by
  simp [bundleHeatCoefficientInCoordinates, hΨ, hJ]

variable [CompleteSpace F]

/-- At the centre the actual next coefficient is its original Laplace-type
source divided by its positive order. No regularity or coefficient formula is
hidden in this identity; the integral at the centre is a constant integral. -/
theorem transportCoefficient_succ_center
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (p : M)
    (hΦ : Φ 0 = p) (hΨ : Ψ p = 0) (hJ : J 0 = 1) (k : ℕ) :
    bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (k + 1) p =
      (((k + 1 : ℕ) : ℝ)⁻¹) •
        (rawBundleConnLap g cov
          (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k) p -
          K p (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k p)) := by
  subst p
  simp only [bundleHeatCoefficientInCoordinates, hΨ, radialIntegral_zero, hJ,
    Real.sqrt_one, inv_one, one_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- In particular the original second coefficient has the factor one half;
its first coefficient and original differential operator remain unchanged. -/
theorem transportCoefficient_two_center
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (p : M)
    (hΦ : Φ 0 = p) (hΨ : Ψ p = 0) (hJ : J 0 = 1) :
    bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 2 p =
      (1 / 2 : ℝ) •
        (rawBundleConnLap g cov
          (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 1) p -
          K p (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 1 p)) := by
  simpa using transportCoefficient_succ_center g cov K Φ Ψ J T a p hΦ hΨ hJ 1

end IndexTheory.SpinCIndex
