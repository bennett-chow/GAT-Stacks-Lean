/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integrating the number of active intervals

The integral of a finite closed-interval occupancy count is the sum of
the interval lengths. A pointwise overlap bound in a containing interval
therefore bounds cardinality times a common lower length. All integrability
is produced; no measurable structure on the indexing type is required.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace MeasureTheory

open Classical in
private theorem interval_count_eq_sum {ι : Type*} (F : Finset ι)
    (l r : ι → ℝ) (u : ℝ) :
    ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ) =
      ∑ i ∈ F, (Icc (l i) (r i)).indicator (fun _ => (1 : ℝ)) u := by
  simp only [Finset.natCast_card_filter, Set.indicator_apply]

private theorem integrable_indicator_Icc_const (l r C : ℝ) :
    Integrable ((Icc l r).indicator (fun _ => C)) volume :=
  (integrableOn_const (by simp : volume (Icc l r) ≠ ⊤) :
    IntegrableOn (fun _ => C) (Icc l r) volume).integrable_indicator measurableSet_Icc

open Classical in
/-- Finite interval occupancy is Lebesgue integrable, including empty,
reversed and degenerate intervals. -/
theorem integrable_card_filter_mem_Icc {ι : Type*} (F : Finset ι) (l r : ι → ℝ) :
    Integrable (fun u : ℝ => ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ))
      volume := by
  simp_rw [interval_count_eq_sum]
  exact integrable_finsetSum F (fun i _ => integrable_indicator_Icc_const (l i) (r i) 1)

open Classical in
/-- The exact integral of the number of active closed intervals. Shared
endpoints count with their full multiplicity but contribute zero time mass. -/
theorem integral_card_filter_mem_Icc {ι : Type*} (F : Finset ι) (l r : ι → ℝ) :
    (∫ u : ℝ, ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ)) =
      ∑ i ∈ F, max (r i - l i) 0 := by
  simp_rw [interval_count_eq_sum]
  rw [integral_finsetSum F (fun i _ => integrable_indicator_Icc_const (l i) (r i) 1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
  simp

open Classical in
/-- A finite interval family with bounded overlap has bounded total lower
length. No positivity is needed until dividing by the common lower length;
the containing interval and the family may both be empty. -/
theorem card_mul_le_of_interval_overlap_le {ι : Type*}
    (F : Finset ι) (l r : ι → ℝ) {L U C δ : ℝ}
    (hlength : ∀ i ∈ F, δ ≤ r i - l i)
    (hsub : ∀ i ∈ F, Icc (l i) (r i) ⊆ Icc L U)
    (hcount : ∀ u ∈ Icc L U,
      ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ) ≤ C) :
    (F.card : ℝ) * δ ≤ C * max (U - L) 0 := by
  have hdom (u : ℝ) :
      ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ) ≤
        (Icc L U).indicator (fun _ => C) u := by
    by_cases hu : u ∈ Icc L U
    · rw [Set.indicator_of_mem hu]
      exact hcount u hu
    · have hempty : F.filter (fun i => u ∈ Icc (l i) (r i)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi hui
        exact hu (hsub i hi hui)
      rw [hempty, Finset.card_empty, Nat.cast_zero, Set.indicator_of_notMem hu]
  calc
    (F.card : ℝ) * δ = ∑ _i ∈ F, δ := by simp
    _ ≤ ∑ i ∈ F, max (r i - l i) 0 :=
      Finset.sum_le_sum (fun i hi => (hlength i hi).trans (le_max_left _ _))
    _ = ∫ u : ℝ, ((F.filter (fun i => u ∈ Icc (l i) (r i))).card : ℝ) :=
      (integral_card_filter_mem_Icc F l r).symm
    _ ≤ ∫ u : ℝ, (Icc L U).indicator (fun _ => C) u :=
      integral_mono (integrable_card_filter_mem_Icc F l r)
        (integrable_indicator_Icc_const L U C) hdom
    _ = C * max (U - L) 0 := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
      simp only [smul_eq_mul, mul_comm]

end MeasureTheory
