/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Truncation.Mass
import RicciFlow.Analysis.Sequences.BoundedIntegerTelescope

/-! # The full integer dyadic mass sum -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace RicciFlow.Analysis.Sobolev

/-- All integer dyadic squared masses form a summable sequence, with total at
most one third of the original squared mass. There is no discarded lower tail. -/
theorem summable_integral_integer_dyadic_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hm : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    Summable (fun k : ℤ => ∫ x,
      levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2 ∂μ) ∧
    (∑' k : ℤ, ∫ x,
      levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2 ∂μ) ≤
      (∫ x, f x ^ 2 ∂μ) / 3 := by
  let A : ℤ → ℝ := fun k => ∫ x,
    levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2 ∂μ
  let F : ℤ → ℝ := fun k => ∫ x, levelTruncation 0 ((2 : ℝ) ^ k) (f x) ^ 2 ∂μ
  have hp (k : ℤ) : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hiA (k : ℤ) : Integrable
      (fun x => levelTruncation ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) (f x) ^ 2) μ :=
    integrable_sq_levelTruncation hm hi (hp k).le
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hiF (k : ℤ) : Integrable (fun x => levelTruncation 0 ((2 : ℝ) ^ k) (f x) ^ 2) μ :=
    integrable_sq_levelTruncation hm hi le_rfl (hp k).le
  have hF (k : ℤ) : 0 ≤ F k ∧ F k ≤ ∫ x, f x ^ 2 ∂μ := by
    refine ⟨integral_nonneg (fun _ => sq_nonneg _), integral_mono_ae (hiF k) hi ?_⟩
    apply Eventually.of_forall
    intro x
    have hlo := (levelTruncation_bounds (hp k).le (f x)).1
    have hhi : levelTruncation 0 ((2 : ℝ) ^ k) (f x) ≤ |f x| := by
      apply (min_le_left _ _).trans
      simpa only [sub_zero] using max_le (le_abs_self (f x)) (abs_nonneg (f x))
    have hh := (sq_le_sq₀ hlo (abs_nonneg (f x))).2 hhi
    rwa [sq_abs] at hh
  have hstep (k : ℤ) : 3 * A k ≤ F (k + 1) - F k := by
    dsimp only [A, F]
    rw [← integral_const_mul, ← integral_sub (hiF (k + 1)) (hiF k)]
    apply integral_mono_ae ((hiA k).const_mul 3) ((hiF (k + 1)).sub (hiF k))
    apply Eventually.of_forall
    intro x
    have he : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    have hh := levelTruncation_sq_le_mass_increment (t := f x) (hp k).le
    simpa only [he, levelTruncation, sub_zero, Pi.sub_apply] using hh
  obtain ⟨hs, hb⟩ := Sequences.summable_of_bounded_integer_telescope
    (fun k => mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      (integral_nonneg (fun _ => sq_nonneg _))) hF hstep
  have hAs : Summable A := (summable_mul_left_iff (by norm_num : (3 : ℝ) ≠ 0)).1 hs
  rw [tsum_mul_left] at hb
  exact ⟨hAs, by linarith⟩

end RicciFlow.Analysis.Sobolev
