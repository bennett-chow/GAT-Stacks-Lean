/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LaplacianRNDensity
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormSingularSupport

/-! Native Lebesgue density of the actual harmonic-gradient correction measure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the actual positive-gradient locus, the native Radon--Nikodym derivative
of the correction measure is the Bochner density plus the Ricci lower-bound term. -/
theorem rnDeriv_gradient_norm_measure_eq_of_harmonic
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    (κ : ℝ) {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) :
    ν.rnDeriv (riemannianVolumeMeasure I M g) =ᵐ[
      (riemannianVolumeMeasure I M g).restrict {x | 0 < normGradSqFun g u x}]
        fun x => ENNReal.ofReal
          ((normSq0S g x 2 (hessTensorAt g u x) +
            ricciTensor g x (gradFun g u x) (gradFun g u x) -
            normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
              Real.sqrt (normGradSqFun g u x) + κ * Real.sqrt (normGradSqFun g u x)) := by
  let q := fun x => Real.sqrt (normGradSqFun g u x)
  have he := normGradSqFun_contMDiff g hu
  have hq : Continuous q := he.continuous.sqrt
  have hid : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, (κ * q x) * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν := by
    intro φ hφ
    have hh := hν φ hφ
    simp only [mul_assoc, integral_const_mul]
    dsimp only [q]
    linarith
  have hU : IsOpen {x | 0 < normGradSqFun g u x} :=
    isOpen_lt continuous_const he.continuous
  have hr := rnDeriv_laplacian_measure_eq_on_contMDiffOn g (continuous_const.mul hq)
    hU (contMDiffOn_sqrt_pos_locus he) hid
  filter_upwards [hr, ae_restrict_mem hU.measurableSet] with x hx hxU
  rw [hx]
  change ENNReal.ofReal (laplacian (LeviCivita g) g q x + κ * q x) = _
  rw [laplacian_gradient_norm_eq_of_harmonic g hu isOpen_univ
    (fun y _ => hharm y) (mem_univ x) hxU]

/-- The original harmonic function constructs one actual measure, retaining all
smooth-test identities, its native Bochner density off the critical set, and
its nonnegative singular part supported on the critical-set boundary. -/
theorem exists_regular_measure_gradient_norm_with_density_and_singular_support
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ)) :
    ∃ ν : Measure M, ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (ν.singularPart (riemannianVolumeMeasure I M g))
        (frontier {x | normGradSqFun g u x = 0})ᶜ = 0 ∧
      (ν.rnDeriv (riemannianVolumeMeasure I M g) =ᵐ[
        (riemannianVolumeMeasure I M g).restrict {x | 0 < normGradSqFun g u x}]
          fun x => ENNReal.ofReal
            ((normSq0S g x 2 (hessTensorAt g u x) +
              ricciTensor g x (gradFun g u x) (gradFun g u x) -
              normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
                Real.sqrt (normGradSqFun g u x) + κ * Real.sqrt (normGradSqFun g u x))) ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
          ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
            κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
              ∂riemannianVolumeMeasure I M g := by
  obtain ⟨ν, hνr, hνf, hνs, hν⟩ :=
    exists_regular_measure_gradient_norm_with_critical_singular_support g hu hharm hκ hRic
  let : ν.Regular := hνr
  exact ⟨ν, hνr, hνf, hνs, rnDeriv_gradient_norm_measure_eq_of_harmonic g hu hharm κ hν, hν⟩

end DifferentialGeometry
