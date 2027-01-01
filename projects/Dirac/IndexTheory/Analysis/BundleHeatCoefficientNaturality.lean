import IndexTheory.Analysis.BundleHeatCoefficientCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Linear coordinate invariance of bundle heat coefficients -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V]

/-- A linear change of the normal-coordinate model leaves the sections defined
by radial recursion unchanged, in every finite order. -/
theorem bundleHeatCoefficientInCoordinates_comp_linearEquiv
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (L : E ≃ₗ[ℝ] E) (k : ℕ) :
    bundleHeatCoefficientInCoordinates g cov K (Φ ∘ L) (L.symm ∘ Ψ) (J ∘ L) T a k =
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k := by
  induction k with
  | zero =>
    funext q
    simp only [bundleHeatCoefficientInCoordinates, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
  | succ k ih =>
    funext q
    simp only [bundleHeatCoefficientInCoordinates, ih, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
    congr 2
    exact (radialIntegral_comp_linear k (fun v => Real.sqrt (J v) • (T (Φ v)).symm
      (rawBundleConnLap g cov (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k) (Φ v) -
        K (Φ v) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a k (Φ v))))
      L.toLinearMap (L.symm (Ψ q))).trans (congrArg _ (L.apply_symm_apply (Ψ q)))

omit [FiniteDimensional ℝ E] in
private theorem map_radialIntegral_equiv (L : F ≃L[ℝ] F) (k : ℕ) (f : E → F) (x : E) :
    L (radialIntegral k f x) = radialIntegral k (fun y => L (f y)) x := by
  simp only [radialIntegral, intervalIntegral, ← map_smul,
    L.integral_comp_comm, map_sub]

/-- Replacing the initial fiber coordinates transports the initial vector but
leaves the actual recursively constructed section unchanged. -/
theorem bundleHeatCoefficientInCoordinates_change_initial_frame
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (L : F ≃L[ℝ] F) (a : F) (k : ℕ) :
    bundleHeatCoefficientInCoordinates g cov K Φ Ψ J (fun q => L.trans (T q)) a k =
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T (L a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext q
    simp only [bundleHeatCoefficientInCoordinates, ih]
    change (Real.sqrt (J (Ψ q)))⁻¹ • T q
      (L (radialIntegral k (fun v => Real.sqrt (J v) • L.symm ((T (Φ v)).symm
        (rawBundleConnLap g cov
          (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T (L a) k) (Φ v) -
          K (Φ v) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T (L a) k (Φ v))))) (Ψ q))) = _
    rw [map_radialIntegral_equiv]
    simp only [map_smul, L.apply_symm_apply]

end DifferentialGeometry.Analysis.HeatEquation
