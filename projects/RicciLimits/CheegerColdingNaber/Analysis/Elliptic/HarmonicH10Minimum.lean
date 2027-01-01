/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.HarmonicH10Orthogonality

/-! Dirichlet-energy minimization against every actual H1_0 perturbation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical energy of a local harmonic H1 representative has an exact
Pythagorean identity under every perturbation in the compact-test H1 closure. -/
theorem tensorH1_energy_add_scalarH10_eq_of_harmonic
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict U] f)
    {v : TensorH1Compl g 0 0} (hv : v ∈ scalarH10 g U) :
    ‖tensorCovGradL2Compl g 0 0 (u + v)‖ ^ 2 =
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 + ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 := by
  have ho := tensorH1_energy_orthogonal_scalarH10_of_harmonic g u hU hf hharm hrep v hv
  rw [map_add, norm_add_sq_real, ho, mul_zero, add_zero]

/-- A smooth local harmonic representative minimizes the canonical Dirichlet
energy over its entire affine H1_0 class, not only over smooth perturbations. -/
theorem tensorH1_energy_minimal_scalarH10_of_harmonic
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g f x = 0)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[(riemannianVolumeMeasure I M g).restrict U] f)
    {v : TensorH1Compl g 0 0} (hv : v ∈ scalarH10 g U) :
    ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 ≤ ‖tensorCovGradL2Compl g 0 0 (u + v)‖ ^ 2 := by
  rw [tensorH1_energy_add_scalarH10_eq_of_harmonic g u hU hf hharm hrep hv]
  exact le_add_of_nonneg_right (sq_nonneg _)
end DifferentialGeometry
