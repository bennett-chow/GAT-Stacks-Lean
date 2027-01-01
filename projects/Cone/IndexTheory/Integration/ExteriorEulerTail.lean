import IndexTheory.Integration.ExteriorCurvatureEnergy
import IndexTheory.Integration.CurvatureIntegrability4

/-! # Absolute Euler integrability from the actual exterior metric coefficients -/
set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace IndexTheory
private local instance : MeasurableSpace Euclidean4 := borel Euclidean4
private local instance : BorelSpace Euclidean4 := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens Euclidean4) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens Euclidean4) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,Euclidean4) U.isOpen)

private local instance : NormedAddCommGroup (Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Actual exterior C² metric decay gives absolute integrability and a uniform
quantitative tail for the canonical Euler density. -/
theorem exists_metricEulerDensity4_integrable_tail_of_coefficient_decay
    (U : TopologicalSpace.Opens Euclidean4)
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) U)
    {C τ R₀ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : U, R₀ ≤ ‖(x : Euclidean4)‖ →
      ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen U g y -
        (show Euclidean4 →L[ℝ] Euclidean4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : Euclidean4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (metricEulerDensity4 g) {x : U | R < ‖(x : Euclidean4)‖}
        (riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ∧
      (∫ x : U in {x : U | R < ‖(x : Euclidean4)‖}, |metricEulerDensity4 g x|
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g) ≤ D * R ^ (-2*τ) := by
  obtain ⟨R₁,D,hR₁,hR₁',hD,henergy⟩ :=
    exists_riemannNormSq_integrable_tail_of_coefficient_decay U g hC hτ hdecay
  let A : ℝ := 33 / (32 * Real.pi^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨R₁,A*D,hR₁,hR₁',mul_nonneg hA hD,fun R hR => ?_⟩
  obtain ⟨hi,ht⟩ := henergy R hR
  refine ⟨integrable_metricEulerDensity4_of_riemannNormSq g hi,?_⟩
  calc
    _ ≤ A * ∫ x : U in {x : U | R < ‖(x : Euclidean4)‖}, riemannNormSq g x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ,Euclidean4)) (M := U) g :=
      integral_abs_metricEulerDensity4_le_riemannNormSq g hi
    _ ≤ A*(D*R^(-2*τ)) := mul_le_mul_of_nonneg_left ht hA
    _ = _ := by ring

end IndexTheory
