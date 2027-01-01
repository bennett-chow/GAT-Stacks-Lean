/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals

/-!
# Integral of the actual Perelman density

On a closed smooth metric slice, integrating the Perelman density gives the
actual density W-entropy. The density may have arbitrary mass. The only
cancellation is the integral of its actual Levi-Civita Laplacian.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped ContDiff Topology Manifold

namespace RicciFlow.Analysis.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Integrating the actual Perelman density on a closed slice gives W-entropy,
without a mass normalization or a heat equation hypothesis. -/
theorem integral_slicePerelmanV_eq_densityWEntropy
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫ x, slicePerelmanV g u τ x ∂riemannianVolumeMeasure I M g) =
      densityWEntropy g τ u := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
    perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hiW : Integrable (fun x => u x *
      (τ * (normGradSqFun g f x + metricScalarAt g x) + f x -
        (Module.finrank ℝ E : ℝ))) μ :=
    (hu.continuous.mul
      (((continuous_const.mul
        ((normGradSqFun_continuous g hf).add (metricScalar_smooth g).continuous)).add
          hf.continuous).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiL : Integrable (laplacian (LeviCivita g) g u) μ :=
    (contMDiff_laplacian_leviCivita g hu).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL0 : (∫ x, laplacian (LeviCivita g) g u x ∂μ) = 0 := by
    have h := integral_mul_laplacian_eq g hu
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)))
    simpa only [one_mul, laplacian_const, mul_zero, integral_zero] using h
  have he (x : M) :
      slicePerelmanV g u τ x =
        u x * (τ * (normGradSqFun g f x + metricScalarAt g x) + f x -
          (Module.finrank ℝ E : ℝ)) - (2 * τ) * laplacian (LeviCivita g) g u x := by
    rw [slicePerelmanV_eq_energy_sub_laplacian g hu hpos hτ x]
    change τ * (normGradSqFun g f x + metricScalarAt g x) * u x +
      (f x - (Module.finrank ℝ E : ℝ)) * u x -
        2 * τ * laplacian (LeviCivita g) g u x = _
    ring
  change (∫ x, slicePerelmanV g u τ x ∂μ) = _
  simp_rw [he]
  rw [integral_sub hiW (hiL.const_mul _), integral_const_mul, hL0, mul_zero, sub_zero]
  rfl

end RicciFlow.Analysis.Entropy
