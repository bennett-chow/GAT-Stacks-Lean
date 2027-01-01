/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Centering a second moment

The mean of a square-integrable Hilbert-space-valued function minimizes its mean
squared distance to a constant. The exact translation identity is the analytic
input to best affine approximation.

This supplies the centering step in Chow–Jiang–Naber, *Singular Sets of Harmonic
Maps and Quantitative Stratification*, Chapter 7, `p:beta_second_moment`, source
snapshot `received-2026-10-23`, without assuming existence of a minimizing plane.
-/

open scoped RealInnerProductSpace ENNReal

namespace MeasureTheory

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} {s : Set E}

/-- A bounded set of finite measure gives every moment of its identity map.
The set itself need not be measurable. -/
theorem memLp_id_restrict_of_isBounded (hs : Bornology.IsBounded s)
    (hμs : μ s ≠ ∞) (p : ℝ≥0∞) : MemLp id p (μ.restrict s) := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hμs
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  apply MemLp.of_bound (by fun_prop) C
  apply (ae_restrict_iff (measurableSet_le measurable_norm measurable_const)).2
  exact Filter.Eventually.of_forall hC

end Bounded

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [IsProbabilityMeasure μ] {f : Ω → E}

/-- Expansion of the mean squared distance to a constant. -/
theorem integral_norm_sub_sq (hf : MemLp f 2 μ) (c : E) :
    ∫ x, ‖f x - c‖ ^ 2 ∂μ =
      (∫ x, ‖f x‖ ^ 2 ∂μ) - 2 * ⟪∫ x, f x ∂μ, c⟫ + ‖c‖ ^ 2 := by
  have hf₁ : Integrable f μ := hf.integrable (by norm_num)
  have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := hf.norm.integrable_sq
  have hi : Integrable (fun x ↦ ⟪f x, c⟫) μ := hf₁.inner_const c
  have hmean : (∫ x, ⟪f x, c⟫ ∂μ) = ⟪∫ x, f x ∂μ, c⟫ := by
    simpa only [real_inner_comm] using integral_inner hf₁ c
  have hmul : Integrable (fun x ↦ 2 * ⟪f x, c⟫) μ := hi.const_mul 2
  have hsub : Integrable (fun x ↦ ‖f x‖ ^ 2 - 2 * ⟪f x, c⟫) μ := hsq.sub hmul
  simp_rw [norm_sub_sq_real]
  rw [integral_add hsub (integrable_const (‖c‖ ^ 2)),
    integral_sub hsq hmul, integral_const_mul, hmean]
  simp

/-- The squared-distance error is the centered second moment plus the squared
distance from the chosen constant to the mean. -/
theorem integral_norm_sub_sq_eq_centered (hf : MemLp f 2 μ) (c : E) :
    ∫ x, ‖f x - c‖ ^ 2 ∂μ =
      (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) + ‖(∫ y, f y ∂μ) - c‖ ^ 2 := by
  rw [integral_norm_sub_sq hf c, integral_norm_sub_sq hf (∫ y, f y ∂μ),
    norm_sub_sq_real, real_inner_self_eq_norm_sq]
  ring

/-- The mean minimizes the mean squared distance to a constant. -/
theorem integral_norm_sub_integral_sq_le (hf : MemLp f 2 μ) (c : E) :
    (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  rw [integral_norm_sub_sq_eq_centered hf c]
  exact le_add_of_nonneg_right (sq_nonneg _)

end MeasureTheory

namespace ContinuousLinearMap

open MeasureTheory

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [IsProbabilityMeasure μ] {f : Ω → E}

/-- Centering also minimizes the squared error seen through a continuous linear
map, in particular through an orthogonal projection. -/
theorem integral_norm_sub_sq_eq_centered (L : E →L[ℝ] F) (hf : MemLp f 2 μ) (c : E) :
    ∫ x, ‖L (f x - c)‖ ^ 2 ∂μ =
      (∫ x, ‖L (f x - ∫ y, f y ∂μ)‖ ^ 2 ∂μ) +
        ‖L ((∫ y, f y ∂μ) - c)‖ ^ 2 := by
  have h := MeasureTheory.integral_norm_sub_sq_eq_centered (L.comp_memLp' hf) (L c)
  simp only [Function.comp_apply] at h
  rw [L.integral_comp_comm (hf.integrable (by norm_num))] at h
  simpa only [map_sub] using h

end ContinuousLinearMap
