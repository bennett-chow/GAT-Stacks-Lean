/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualIntegral

/-!
# Subtraction for the actual integrable residual operator

True integrability of both original inputs is retained explicitly. The result
is an identity of the genuine manifold integrals against the earlier volume.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
namespace HeatParametrix
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Genuine integrability of each input makes the actual residual operator
preserve their difference; a bound on a totalized integral is not substituted. -/
theorem normalResidualOperator_sub
    (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M)))
    (ρ : ℝ) (N : ℕ) (s t : ℝ) (φ η : M → ℝ)
    (hφ : ∀ x : M, Integrable (fun y =>
        coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) (t, y, x) * φ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)))
    (hη : ∀ x : M, Integrable (fun y =>
        coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) (t, y, x) * η y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s))) :
    normalResidualOperator g Q ψ D ρ N s t (φ - η) =
      normalResidualOperator g Q ψ D ρ N s t φ -
        normalResidualOperator g Q ψ D ρ N s t η := by
  funext x
  change (∫ y, coefficientHeatOperator g Q (normalParametrix g ψ D ρ N s) (t, y, x) * (φ y - η y)
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) = _
  simp_rw [mul_sub]
  exact integral_sub (hφ x) (hη x)

end HeatParametrix
