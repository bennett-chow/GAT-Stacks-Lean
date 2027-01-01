/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A single continuous approximation sequence for square-integrable data -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.WeaklyRegular]

/-- Every square-integrable real datum has one sequence of bounded continuous
approximants with integrable squared errors tending to zero. -/
theorem exists_continuous_square_approx {u : X → ℝ} (hu : MemLp u 2 μ) :
    ∃ v : ℕ → X → ℝ, (∀ j, Continuous (v j) ∧ MemLp (v j) 2 μ) ∧
      (∀ j, Integrable (fun x => (v j x - u x) ^ 2) μ) ∧
      Tendsto (fun j => ∫ x, (v j x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hu
  have hex (j : ℕ) := hu'.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
  choose v hv hvm using hex
  have hi (j : ℕ) : MemLp (fun x => v j x - u x) 2 μ := by
    exact (by simpa using hvm j : MemLp (v j) 2 μ).sub hu
  refine ⟨fun j => v j, fun j => ⟨(v j).continuous, by simpa using hvm j⟩,
    fun j => (memLp_two_iff_integrable_sq (hi j).aestronglyMeasurable).1 (hi j), ?_⟩
  apply squeeze_zero (fun j => integral_nonneg fun x => sq_nonneg _)
    (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  convert hv j using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (v j x - u x) ^ 2 = ‖u x - v j x‖ ^ (2 : ℝ)
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    Real.norm_eq_abs, sq_abs, sub_sq_comm]

end RicciFlow.Analysis.Integration.Integral
