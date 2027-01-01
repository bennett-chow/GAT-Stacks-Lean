/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.SecondDerivativeBounds
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Uniform derivative bounds for rescaled compactly supported functions

The constants belong to the fixed profile. Translation and positive scaling
contribute exactly one or two inverse powers of the scale.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem compact_jet_bounds {f : E → F}
    (hcompact : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ∃ A B : ℝ, (∀ x, ‖fderiv ℝ f x‖ ≤ A) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hd.fderiv_right (m := 0) (by norm_num)).continuous
  have hc1 : HasCompactSupport (fderiv ℝ f) := HasCompactSupport.fderiv ℝ (f := f) hcompact
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) :=
    HasCompactSupport.fderiv ℝ (f := fderiv ℝ f) hc1
  have hn1 : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    Continuous.norm (f := fderiv ℝ f) hd.continuous
  have hn2 : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) :=
    Continuous.norm (f := fderiv ℝ (fderiv ℝ f)) hdd
  obtain ⟨A, hA⟩ := hn1.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.norm (f := fderiv ℝ f) hc1)
  obtain ⟨B, hB⟩ := hn2.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.norm (f := fderiv ℝ (fderiv ℝ f)) hc2)
  exact ⟨A, B, fun x => hA (mem_range_self x), fun x => hB (mem_range_self x)⟩

/-- A fixed compactly supported C² profile has uniform scaled first and second
derivative bounds, independent of center and positive scale. -/
theorem HasCompactSupport.exists_scaled_fderiv_bounds {f : E → F}
    (hcompact : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ∃ A B : ℝ≥0, ∀ (a : E) (r : ℝ), 0 < r → ∀ x : E,
      r * ‖fderiv ℝ (fun y => f (r⁻¹ • (y - a))) x‖ ≤ (A : ℝ) ∧
      r ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun y => f (r⁻¹ • (y - a)))) x‖ ≤ (B : ℝ) := by
  obtain ⟨A, B, hA, hB⟩ := compact_jet_bounds hcompact hf
  let A' : ℝ≥0 := ⟨max A 0, le_max_right _ _⟩
  let B' : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  refine ⟨A', B', ?_⟩
  intro a r hr x
  let T : E → E := fun y => r⁻¹ • (y - a)
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have ht : ContDiff ℝ 2 T := (contDiff_id.sub contDiff_const).const_smul _
  have hD (y : E) : fderiv ℝ T y = L := by
    exact ((hasFDerivAt_id y).sub_const a |>.const_smul r⁻¹).fderiv
  have hDD : fderiv ℝ (fderiv ℝ T) x = 0 := by
    rw [funext hD, fderiv_const_apply]
  have hL : ‖L‖ ≤ r⁻¹ := by
    calc
      _ = r⁻¹ * ‖ContinuousLinearMap.id ℝ E‖ := by
        change ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      _ ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_id_le) (inv_nonneg.mpr hr.le)
      _ = _ := mul_one _
  have hf1 : ‖fderiv ℝ (f ∘ T) x‖ ≤ (A' : ℝ) * r⁻¹ := by
    rw [fderiv_comp x (hf.differentiable (by norm_num) _) (ht.differentiable (by norm_num) _), hD]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul ((hA _).trans (le_max_left _ _)) hL (norm_nonneg _) A'.coe_nonneg)
  have hf2 : ‖fderiv ℝ (fderiv ℝ (f ∘ T)) x‖ ≤ (B' : ℝ) * (r⁻¹) ^ 2 := by
    have h := (ht.contDiffAt (x := x)).norm_fderiv_fderiv_comp_le hf.contDiffAt
    rw [hDD, hD, opNorm_zero, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul ((hB _).trans (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg L) hL 2) (sq_nonneg _) B'.coe_nonneg)
  constructor
  · calc
      _ ≤ r * ((A' : ℝ) * r⁻¹) := mul_le_mul_of_nonneg_left hf1 hr.le
      _ = _ := by field_simp
  · calc
      _ ≤ r ^ 2 * ((B' : ℝ) * (r⁻¹) ^ 2) := mul_le_mul_of_nonneg_left hf2 (sq_nonneg r)
      _ = _ := by field_simp
