/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormAbsolutelyContinuous
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.GradientNormRNDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The explicit scalar Bochner density extends through the entire critical set. -/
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

/-- The native RN density formula holds almost everywhere on the whole original
manifold, with the canonical zero extension of the quotient at critical points. -/
theorem rnDeriv_gradient_norm_measure_eq_ae_of_harmonic
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    (hharm : ∀ x, laplacian (LeviCivita g) g u x = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hRic : ricciBoundedBelowOn g univ (-κ))
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, Real.sqrt (normGradSqFun g u x) * ΔG g φ x
        ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂ν) -
          κ * ∫ x, Real.sqrt (normGradSqFun g u x) * φ x
            ∂riemannianVolumeMeasure I M g) :
    ν.rnDeriv (riemannianVolumeMeasure I M g) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => ENNReal.ofReal
        ((normSq0S g x 2 (hessTensorAt g u x) +
          ricciTensor g x (gradFun g u x) (gradFun g u x) -
          normGradSqFun g (fun y => Real.sqrt (normGradSqFun g u y)) x) /
            Real.sqrt (normGradSqFun g u x) + κ * Real.sqrt (normGradSqFun g u x)) := by
  let μ := riemannianVolumeMeasure I M g
  let Z := {x | normGradSqFun g u x = 0}
  have hZ : MeasurableSet Z :=
    (isClosed_eq (normGradSqFun_contMDiff g hu).continuous continuous_const).measurableSet
  have hcrit := measure_critical_set_eq_zero_of_harmonic_gradient_identity g hu hharm hκ hRic hν
  have hzero : (∫⁻ x in Z, ν.rnDeriv μ x ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ = (μ.withDensity (ν.rnDeriv μ)) Z := (withDensity_apply _ hZ).symm
      _ ≤ ν Z := Measure.withDensity_rnDeriv_le ν μ Z
      _ = 0 := hcrit
  have hz := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv ν μ)).mp hzero
  have hpSet : MeasurableSet {x | 0 < normGradSqFun g u x} :=
    (isOpen_lt continuous_const (normGradSqFun_contMDiff g hu).continuous).measurableSet
  have hp := (ae_restrict_iff' hpSet).mp
    (rnDeriv_gradient_norm_measure_eq_of_harmonic g hu hharm κ hν)
  have hz' := (ae_restrict_iff' hZ).mp hz
  filter_upwards [hp, hz'] with x hxp hxz
  by_cases hh : 0 < normGradSqFun g u x
  · exact hxp hh
  · have he : normGradSqFun g u x = 0 :=
      le_antisymm (not_lt.mp hh) (normGradSqFun_nonneg g u x)
    rw [hxz he]
    simp only [he, Real.sqrt_zero, div_zero, mul_zero, add_zero, ENNReal.ofReal_zero, Pi.zero_apply]

end DifferentialGeometry
