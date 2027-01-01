/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationProfile
import RicciFlow.VolumeDichotomy.GaussianExhaustion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Removing all bounded value saturations in the tested weak heat equation -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RicciFlow.VolumeDichotomy

theorem regularityValueTruncation_abs_le_input {m : ℝ} (hm : 0 < m) (z : ℝ) :
    |regularityValueTruncation m z| ≤ |z| := by
  rw [regularityValueTruncation,abs_mul,abs_of_pos hm]
  calc
    m * |Real.arctan (z/m)| ≤ m*|z/m| := mul_le_mul_of_nonneg_left Real.abs_arctan_le_abs hm.le
    _ = |z| := by rw [abs_div,abs_of_pos hm]; field_simp

theorem tendsto_regularityValueTruncation_input (z : ℝ) :
    Tendsto (fun n : ℕ => regularityValueTruncation ((n : ℝ)+1) z) atTop (𝓝 z) := by
  let s := fun n : ℕ => 1/((n : ℝ)+1)
  have hs : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 0 < 1/((n : ℝ)+1) by positivity)⟩
  have hd : HasDerivAt (fun w : ℝ => Real.arctan (z*w)) z 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).const_mul z).arctan using 1; simp
  have hl := hd.tendsto_slope_zero_right.comp hs
  simpa [Function.comp_def,s,regularityValueTruncation,smul_eq_mul,div_eq_mul_inv] using hl

theorem tendsto_regularityValueTruncationSecond_zero (z : ℝ) :
    Tendsto (fun n : ℕ => regularityValueTruncationSecond ((n : ℝ)+1) z) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => 2 / ((n : ℝ)+1)) (fun n => by
    rw [Real.norm_eq_abs]
    exact regularityValueTruncationSecond_abs_le (by positivity) z)
  simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)

/-- For a compact spacetime test, A is its adjoint heat operator and W is
its product with the gradient energy. The local integrability of these two
pairings suffices to pass from the forced saturation equations to zero defect. -/
theorem weak_heat_integral_eq_zero_of_all_saturations
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (u A W : X → ℝ)
    (hu : AEStronglyMeasurable u μ) (hA : AEStronglyMeasurable A μ)
    (hpair : Integrable (fun x => u x * A x) μ) (hW : Integrable W μ)
    (hweak : ∀ n : ℕ, (∫ x, regularityValueTruncation ((n : ℝ)+1) (u x)*A x ∂μ) =
      ∫ x, regularityValueTruncationSecond ((n : ℝ)+1) (u x)*W x ∂μ) :
    (∫ x, u x * A x ∂μ) = 0 := by
  have huLim := tendsto_integral_of_dominated_convergence (fun x => |u x * A x|)
    (fun n : ℕ =>
      (((regularityValueTruncation_contDiff ((n : ℝ)+1)).continuous).comp_aestronglyMeasurable
        hu).mul hA) hpair.abs
    (fun n => ae_of_all _ fun x => by
      change |regularityValueTruncation ((n : ℝ)+1) (u x)*A x| ≤ |u x * A x|
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (regularityValueTruncation_abs_le_input (by positivity) _)
        (abs_nonneg (A x)))
    (ae_of_all _ fun x => (tendsto_regularityValueTruncation_input (u x)).mul_const (A x))
  have hwLim := (integral_bounded_multiplier_tendsto μ W hW
    (fun n x => regularityValueTruncationSecond ((n : ℝ)+1) (u x))
    (C := 2) (l := 0)
    (fun n => (regularityValueTruncationSecond_continuous _).comp_aestronglyMeasurable hu)
    (fun n x => (regularityValueTruncationSecond_abs_le (by positivity) (u x)).trans
      ((div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])))
    (fun x => tendsto_regularityValueTruncationSecond_zero (u x))).2
  change Tendsto (fun n : ℕ => ∫ x, regularityValueTruncation ((n : ℝ)+1) (u x)*A x ∂μ)
    atTop (𝓝 (∫ x, u x * A x ∂μ)) at huLim
  simp only [hweak] at huLim
  exact tendsto_nhds_unique huLim (by simpa using hwLim)

end RicciFlow.VolumeDichotomy
