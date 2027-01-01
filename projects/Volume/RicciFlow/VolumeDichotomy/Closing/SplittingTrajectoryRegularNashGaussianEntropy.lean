/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Integration.GaussianMoment
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.Lp

/-! # Exact entropy of the same Euclidean heat kernel used by Duhamel -/
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Literal normalization of the DG heat kernel at age one. -/
theorem regularNash_heatKernel_one (x : V) :
    heatKernel 1 x = (4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 4) := by
  simp only [heatKernel,heatScale,Real.sqrt_one,one_pow,inv_one,one_smul,one_mul,
    baseHeat,baseHeatMass]
  rw [show Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi by ring]
  rw [← Real.rpow_neg (by positivity : 0 ≤ 4 * Real.pi)]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The normalized logarithmic potential of this literal kernel is the
quadratic norm, without a coordinate-Jacobian term inside its logarithm. -/
theorem regularNash_heatKernel_one_potential (x : V) :
    -Real.log (heatKernel 1 x) - (Module.finrank ℝ V : ℝ) / 2 * Real.log (4 * Real.pi) =
      ‖x‖ ^ 2 / 4 := by
  rw [regularNash_heatKernel_one,Real.log_mul
    (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_rpow (by positivity)]
  ring

/-- The actual age-one Euclidean entropy density is integrable and its
mean is exactly half the ambient real dimension. -/
theorem regularNash_heatKernel_one_entropy :
    Integrable (fun x : V =>
      (-Real.log (heatKernel 1 x) - (Module.finrank ℝ V : ℝ) / 2 * Real.log (4 * Real.pi)) *
        heatKernel 1 x) ∧
    (∫ x : V,
      (-Real.log (heatKernel 1 x) - (Module.finrank ℝ V : ℝ) / 2 * Real.log (4 * Real.pi)) *
        heatKernel 1 x) = (Module.finrank ℝ V : ℝ) / 2 := by
  have heq (x : V) :
      (-Real.log (heatKernel 1 x) - (Module.finrank ℝ V : ℝ) / 2 * Real.log (4 * Real.pi)) *
        heatKernel 1 x =
      (4 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2) *
        (‖x‖ ^ 2 / 4 * Real.exp (-‖x‖ ^ 2 / 4)) := by
    rw [regularNash_heatKernel_one_potential,regularNash_heatKernel_one]
    ring
  simpa only [heq] using RicciFlow.Analysis.Integration.normalized_gaussian_entropy_integral
    (E := V)

end RicciFlow.VolumeDichotomy.Closing
