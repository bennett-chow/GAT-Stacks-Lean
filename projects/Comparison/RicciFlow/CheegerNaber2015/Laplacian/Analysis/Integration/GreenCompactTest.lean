/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities

/-! Green's identity with a compact test function on a noncompact manifold. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integration by parts places compact support on the test function, with no
compactness or completeness assumption on the ambient manifold. -/
theorem integral_inner_gradFun_eq_neg_integral_test_laplacian
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x) ∂riemannianVolumeMeasure I M g) =
      -∫ x, φ x * ΔG g ⟨u, hu⟩ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hΔφc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  have hφΔu : Integrable (fun x => φ x * ΔG g ⟨u, hu⟩ x) μ :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨u, hu⟩).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have huΔφ : Integrable (fun x => u x * ΔG g ⟨φ, hφ⟩ x) μ :=
    (hu.continuous.mul (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous).integrable_of_hasCompactSupport
      hΔφc.mul_left
  have hsecond := green_second_identity_of_hasCompactSupport g hφ hu (Or.inl hφc)
  rw [integral_sub hφΔu huΔφ, sub_eq_zero] at hsecond
  have hfirst := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian g hu hφ hφc
  rw [← hsecond] at hfirst
  exact hfirst

end DifferentialGeometry
