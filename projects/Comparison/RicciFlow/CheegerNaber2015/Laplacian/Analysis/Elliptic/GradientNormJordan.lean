/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianAbsolutelyContinuousJordan
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormAbsolutelyContinuous

/-! Entire-domain absolutely continuous Jordan measures for scalar gradient lengths. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar harmonic-gradient length has whole-domain native Jordan
measures, both absolutely continuous, even when their total mass is infinite.
No gradient bound and no cutoff are required. -/
theorem exists_absolutelyContinuous_jordan_measures_gradient_norm_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    let q := fun x => Real.sqrt (normGradSqFun g u x)
    let μ := riemannianVolumeMeasure I M g
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ μ.withDensity (fun x => ENNReal.ofReal (κ * q x)) ∧
      P ≪ μ ∧ N ≪ μ ∧ P.singularPart μ = 0 ∧ N.singularPart μ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂μ) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  obtain ⟨ν, hνr, _, hνac, _, hν⟩ :=
    exists_absolutelyContinuous_measure_laplacian_gradient_norm_of_harmonic g hu hharm hκ hRic
  let : ν.Regular := hνr
  have hq : Continuous q := (normGradSqFun_contMDiff g hu).continuous.sqrt
  apply exists_absolutelyContinuous_jordan_measures_of_laplacian_correction
    g (hq.const_mul κ) (fun x => mul_nonneg hκ (Real.sqrt_nonneg _)) hνac
  intro φ hφ
  have ht := hν φ hφ
  have he : (∫ x, (κ * q x) * φ x ∂μ) = κ * ∫ x, q x * φ x ∂μ := by
    simp only [mul_assoc, integral_const_mul]
  rw [he]
  change (∫ x, q x * ΔG g φ x ∂μ) = (∫ x, φ x ∂ν) - κ * ∫ x, q x * φ x ∂μ at ht
  linarith
end DifferentialGeometry
