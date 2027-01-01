/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vanishing integrated value-truncation error using only gradient energy -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The excess coefficient in the actual residual and Gram bound. -/
def regularityValueTruncationLoss (m z : ℝ) : ℝ :=
  2 / m + 1 - (regularityValueTruncationSlope m z)^2

theorem regularityValueTruncationLoss_continuous (m : ℝ) :
    Continuous (regularityValueTruncationLoss m) := by
  have hd : Continuous (regularityValueTruncationSlope m) :=
    continuous_iff_continuousAt.mpr fun z =>
      (regularityValueTruncationSlope_hasDerivAt m z).continuousAt
  exact continuous_const.sub (hd.pow 2)

theorem regularityValueTruncationLoss_bounds (n : ℕ) (z : ℝ) :
    regularityValueTruncationLoss ((n : ℝ) + 1) z ∈ Icc (0 : ℝ) 3 := by
  have hd := regularityValueTruncationSlope_mem_Icc ((n : ℝ) + 1) z
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : 0 < (n : ℝ) + 1 := by positivity
  have hdiv : 2 / ((n : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) hn
  have hdiv0 : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  dsimp [regularityValueTruncationLoss]
  constructor <;> nlinarith [hd.1, hd.2, sq_nonneg (regularityValueTruncationSlope ((n : ℝ) + 1) z)]

theorem tendsto_regularityValueTruncationLoss (z : ℝ) :
    Tendsto (fun n : ℕ => regularityValueTruncationLoss ((n : ℝ) + 1) z) atTop (𝓝 0) := by
  have htop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))
  have hz : Tendsto (fun n : ℕ => z / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hd : Tendsto (fun n : ℕ => regularityValueTruncationSlope ((n : ℝ) + 1) z)
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds.add (hz.pow 2)).inv₀ (by norm_num : (1 : ℝ) + 0^2 ≠ 0)
    simpa only [regularityValueTruncationSlope, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one]
      using h
  have htwo : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  simpa only [regularityValueTruncationLoss, zero_add, one_pow, sub_self] using
    (htwo.add_const 1).sub (hd.pow 2)

section Measure
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u e : X → ℝ}

/-- Honest integrability of the excess; no square-integrability of the coordinate
is required, on a slice or on a measurable spacetime carrier. -/
theorem regularityValueTruncationLoss_integrable
    (hu : AEStronglyMeasurable u μ) (he : Integrable e μ) (n : ℕ) :
    Integrable (fun x => regularityValueTruncationLoss ((n : ℝ) + 1) (u x) * e x) μ := by
  apply (he.abs.const_mul 3).mono'
    (((regularityValueTruncationLoss_continuous _).comp_aestronglyMeasurable hu).mul
      he.aestronglyMeasurable)
  exact ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul,
      abs_of_nonneg (regularityValueTruncationLoss_bounds n (u x)).1]
    exact mul_le_mul_of_nonneg_right (regularityValueTruncationLoss_bounds n (u x)).2 (abs_nonneg _)

/-- The integrated excess in the actual truncation estimate tends to zero.
Only measurability of the coordinate and integrability of gradient energy enter. -/
theorem integral_regularityValueTruncationLoss_tendsto_zero
    (hu : AEStronglyMeasurable u μ) (he : Integrable e μ) :
    Tendsto (fun n : ℕ => ∫ x, regularityValueTruncationLoss ((n : ℝ) + 1) (u x) * e x ∂μ)
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => regularityValueTruncationLoss ((n : ℝ) + 1) (u x) * e x) μ :=
    fun n => (regularityValueTruncationLoss_integrable hu he n).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ x,
      ‖regularityValueTruncationLoss ((n : ℝ) + 1) (u x) * e x‖ ≤ 3 * |e x| := by
    intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (regularityValueTruncationLoss_bounds n (u x)).1]
    exact mul_le_mul_of_nonneg_right (regularityValueTruncationLoss_bounds n (u x)).2 (abs_nonneg _)
  have hlim : ∀ x, Tendsto
      (fun n : ℕ => regularityValueTruncationLoss ((n : ℝ) + 1) (u x) * e x) atTop (𝓝 (0 : ℝ)) :=
    fun x => by simpa only [zero_mul] using
      (tendsto_regularityValueTruncationLoss (u x)).mul_const (e x)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x => 3 * |e x|) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun n => ae_of_all μ (hbound n)) (he.abs.const_mul 3)
    (ae_of_all μ hlim)
end Measure
end RicciFlow.VolumeDichotomy
