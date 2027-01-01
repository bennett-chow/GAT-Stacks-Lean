/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskSubmean
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Equality in a circle mean at a maximum

Subtracting a linear function preserves the submean inequality.
At a maximum the nonnegative deficit has integral zero, hence
vanishes everywhere for a continuous profile and a full-support
circle measure.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace Real

variable {ν : Measure Circle} [IsProbabilityMeasure ν]

/-- The real coordinate averages to zero by a half turn. -/
theorem circle_re_zero (ν : Measure Circle) [ν.IsMulRightInvariant] :
    (∫ i : Circle, (i : ℂ).re ∂ν) = 0 := by
  have h := integral_mul_right_eq_self (μ := ν) (fun i : Circle => (i : ℂ).re) (-1)
  simp only [Circle.coe_neg, mul_neg, mul_one, Complex.neg_re,
    integral_neg] at h
  linarith

/-- Subtract any linear function before applying the maximum test. -/
theorem circle_subtract_slope [ν.IsMulRightInvariant] {f : ℝ → ℝ} (cf : Continuous f)
    {r d : ℝ} (mean : f r ≤ ∫ i : Circle, f (r + d * (i : ℂ).re) ∂ν) (k : ℝ) :
    f r - k * r ≤ ∫ i : Circle, f (r + d * (i : ℂ).re) - k * (r + d * (i : ℂ).re) ∂ν := by
  have ci : Continuous (fun i : Circle => (i : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have ci' : Integrable (fun i : Circle => d * (i : ℂ).re) ν :=
    (continuous_const.mul ci).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ct : Continuous (fun i : Circle => r + d * (i : ℂ).re) :=
    continuous_const.add (continuous_const.mul ci)
  have hi : Integrable (fun i : Circle => f (r + d * (i : ℂ).re)) ν :=
    (cf.comp ct).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun i : Circle => k * (r + d * (i : ℂ).re)) ν :=
    ((integrable_const r).add ci').const_mul k
  rw [integral_sub hi hj, integral_const_mul, integral_add (integrable_const _) ci',
    integral_const_mul, circle_re_zero, integral_const, probReal_univ, one_smul,
    mul_zero, add_zero]
  exact sub_le_sub mean le_rfl

/-- A continuous function bounded by its lower bound on the
average is constant. The full-support hypothesis is essential. -/
theorem circle_maximum [ν.IsOpenPosMeasure] {g : Circle → ℝ} {c : ℝ}
    (cg : Continuous g) (top : ∀ i, g i ≤ c) (mean : c ≤ ∫ i, g i ∂ν) : ∀ i, g i = c := by
  have gi : Integrable g ν :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun i => c - g i) ν := (integrable_const c).sub gi
  have nonneg : 0 ≤ fun i => c - g i := fun i => sub_nonneg.mpr (top i)
  have zero : (∫ i, c - g i ∂ν) = 0 := by
    apply le_antisymm _ (integral_nonneg nonneg)
    rw [integral_sub (integrable_const c) gi, integral_const, probReal_univ, one_smul]
    exact sub_nonpos.mpr mean
  have ae := (integral_eq_zero_iff_of_nonneg nonneg hi).mp zero
  have eq := Measure.eq_of_ae_eq ae (continuous_const.sub cg) continuous_const
  intro i
  exact (sub_eq_zero.mp (congrFun eq i)).symm

end Real
