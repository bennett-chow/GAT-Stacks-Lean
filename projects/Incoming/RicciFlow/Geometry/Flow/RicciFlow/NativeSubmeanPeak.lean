/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartError

/-! # Transfer of a maximum to the smooth piece -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For each truncation use bounded smooth approximations at a fixed
center. The measure and submean factor precede all truncations. -/
def nativePeakTests {R : Type*} [MeasurableSpace R] (S : Set R) (v : R → ℝ) (x : R) : Prop :=
  ∃ (μ : Measure R) (A : ℝ), IsFiniteMeasure μ ∧ (∀ᵐ y ∂μ, y ∈ S) ∧
    ∀ n : ℕ, ∃ (w : ℕ → R → ℝ) (B : ℝ),
      (∀ j, AEStronglyMeasurable (w j) μ ∧ (∀ᵐ y ∂μ, ‖w j y‖ ≤ B) ∧
        w j x ≤ A * ∫ y, w j y ∂μ) ∧
      ∀ y ∈ insert x S, Tendsto (fun j => w j y) atTop (𝓝 (max 0 (1 + n * (v y - v x))))

/-- A maximum on the closure is attained on the piece itself. -/
def nativeSubmeanPeakContract : Prop :=
  ∀ {R : Type*} [MeasurableSpace R] (S : Set R) (v : R → ℝ) (x : R),
    Measurable v → (∀ y ∈ S, v y ≤ v x) → nativePeakTests S v x →
    ∃ y ∈ S, v y = v x

/-- Remove the smoothing with n fixed. Then let n tend to infinity.
If the maximum were missed, all the limiting tests would tend to zero
on the piece while their value at the center remains one. -/
theorem native_submean_peak : nativeSubmeanPeakContract := by
  intro R _ S v x hv hmax htest
  obtain ⟨μ, A, hμ, hs, htest⟩ := htest
  let p := fun (n : ℕ) y => max 0 (1 + n * (v y - v x))
  have lower (n : ℕ) : 1 ≤ A * ∫ y, p n y ∂μ := by
    obtain ⟨w, B, hw, hlim⟩ := htest n
    have hi : Tendsto (fun j => ∫ y, w j y ∂μ) atTop (𝓝 (∫ y, p n y ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => B) (fun j => (hw j).1)
        (integrable_const _) (fun j => (hw j).2.1)
        (hs.mono fun y hy => hlim y (mem_insert_of_mem _ hy))
    have hx : Tendsto (fun j => w j x) atTop (𝓝 1) := by
      simpa using hlim x (mem_insert x S)
    exact le_of_tendsto_of_tendsto hx (hi.const_mul A)
      (Eventually.of_forall fun j => (hw j).2.2)
  by_contra h
  have hu (n : ℕ) : ∀ᵐ y ∂μ, ‖p n y‖ ≤ 1 := by
    filter_upwards [hs] with y hy
    have hle := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (hmax y hy))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _ : (0 : ℝ) ≤ p n y)]
    exact max_le zero_le_one (add_le_of_nonpos_right hle)
  have hz : ∀ᵐ y ∂μ, Tendsto (fun n => p n y) atTop (𝓝 0) := by
    filter_upwards [hs] with y hy
    have hh : v y < v x := lt_of_le_of_ne (hmax y hy) (fun he => h ⟨y, hy, he⟩)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / (v x - v y)))] with n hn
    have hmul := (div_le_iff₀ (sub_pos.mpr hh)).mp hn
    exact (max_eq_left (show 1 + (n : ℝ) * (v y - v x) ≤ 0 by linarith)).symm
  have hi : Tendsto (fun n => ∫ y, p n y ∂μ) atTop (𝓝 (∫ _ : R, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const _) hu hz
    intro n
    exact (show Measurable (p n) by unfold p; fun_prop).aestronglyMeasurable
  have hb := ge_of_tendsto (hi.const_mul A) (Eventually.of_forall lower)
  exact (zero_lt_one : (0 : ℝ) < 1).not_ge (by simpa using hb)

end DifferentialGeometry.PDE.RicciFlow
end
