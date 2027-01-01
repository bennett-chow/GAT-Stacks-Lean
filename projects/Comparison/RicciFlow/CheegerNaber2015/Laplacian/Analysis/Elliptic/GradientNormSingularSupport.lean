/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianSingularSupport
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormDensity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormMeasure

/-! Harmonic-gradient correction measures have the actual critical-boundary support. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual harmonic-gradient correction measure has native Lebesgue singular
part supported on the boundary of the actual zero-gradient-energy set. -/
theorem singularPart_gradient_norm_compl_critical_frontier_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (κ : ℝ) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) :
    (ν.singularPart (riemannianVolumeMeasure I M g))
      (frontier {x | normGradSqFun g u x = 0})ᶜ = 0 := by
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  have hq : Continuous q := (normGradSqFun_contMDiff g hu).continuous.sqrt
  have hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, (κ * q x) * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν := by
    intro φ hφ
    have hh := hν φ hφ
    simp only [mul_assoc, integral_const_mul]
    dsimp only [q]
    linarith
  have hqs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q {x | q x = 0}ᶜ := by
    apply (contMDiffOn_sqrt_pos_locus (normGradSqFun_contMDiff g hu)).mono
    intro x hx
    have he : normGradSqFun g u x ≠ 0 := by
      intro he
      apply hx
      change Real.sqrt (normGradSqFun g u x) = 0
      rw [he, Real.sqrt_zero]
    exact lt_of_le_of_ne (normGradSqFun_nonneg g u x) (Ne.symm he)
  have hh := singularPart_compl_frontier_zero_eq_zero_of_laplacian
    g (continuous_const.mul hq) hqs hid
  have hz : {x | q x = 0} = {x | normGradSqFun g u x = 0} := by
    ext x
    exact Real.sqrt_eq_zero (normGradSqFun_nonneg g u x)
  rwa [hz] at hh

/-- The measure and its critical-boundary singular support are both constructed
from the original harmonic function and Ricci lower bound. -/
theorem exists_regular_measure_gradient_norm_with_critical_singular_support
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (ν.singularPart (riemannianVolumeMeasure I M g))
        (frontier {x | normGradSqFun g u x = 0})ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
            κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨ν, hνr, hνf, hν⟩ := exists_regular_measure_laplacian_gradient_norm_of_harmonic
    g hu hharm hκ hRic
  let : ν.Regular := hνr
  exact ⟨ν, hνr, hνf,
    singularPart_gradient_norm_compl_critical_frontier_eq_zero g hu κ hν, hν⟩

end DifferentialGeometry
