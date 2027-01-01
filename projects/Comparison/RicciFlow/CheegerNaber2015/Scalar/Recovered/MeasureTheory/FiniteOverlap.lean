/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing local nonnegative integral estimates

A finite family with multiplicity bounded by `N` counts each point at most `N`
times. This controls sums of local energies even when the total energy is
infinite. The localized version uses the ambient restricted measure directly.
The final theorem combines a cover, enlarged-set overlap and local estimates;
it does not assume or prove the analytic local estimates needed in CN15.
-/

open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory

open Classical in
/-- Sum integrals over a measurable finite family using its pointwise overlap bound. -/
theorem sum_setLIntegral_le_of_bounded_overlap
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (A : ι → Set X) (hA : ∀ i ∈ s, MeasurableSet (A i))
    {f : X → ℝ≥0∞} (hf : Measurable f) {N : ℝ≥0∞}
    (hover : ∀ x, ((s.filter (fun i => x ∈ A i)).card : ℝ≥0∞) ≤ N) :
    ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ ≤ N * ∫⁻ x, f x ∂μ := by
  classical
  have hpoint (x : X) : ∑ i ∈ s, (A i).indicator f x =
      ((s.filter (fun i => x ∈ A i)).card : ℝ≥0∞) * f x := by
    simp only [indicator_apply, ← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ s, ∫⁻ x, (A i).indicator f x ∂μ :=
      Finset.sum_congr rfl fun i hi => (lintegral_indicator (hA i hi) f).symm
    _ = ∫⁻ x, ∑ i ∈ s, (A i).indicator f x ∂μ :=
      (lintegral_finsetSum s (fun i hi => hf.indicator (hA i hi))).symm
    _ ≤ ∫⁻ x, N * f x ∂μ := lintegral_mono fun x => by
      rw [hpoint]
      exact mul_le_mul' (hover x) le_rfl
    _ = _ := lintegral_const_mul _ hf

open Classical in
/-- Localize the overlap estimate to a common ambient set, with no measurability
assumption on that ambient set. -/
theorem sum_setLIntegral_le_of_bounded_overlap_subset
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (A : ι → Set X) (hA : ∀ i ∈ s, MeasurableSet (A i))
    {U : Set X} (hsub : ∀ i ∈ s, A i ⊆ U)
    {f : X → ℝ≥0∞} (hf : Measurable f) {N : ℝ≥0∞}
    (hover : ∀ x, ((s.filter (fun i => x ∈ A i)).card : ℝ≥0∞) ≤ N) :
    ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ ≤ N * ∫⁻ x in U, f x ∂μ := by
  have h := sum_setLIntegral_le_of_bounded_overlap (μ.restrict U) s A hA hf hover
  have heq (i : ι) (hi : i ∈ s) : ∫⁻ x in A i, f x ∂μ.restrict U =
      ∫⁻ x in A i, f x ∂μ := by
    rw [Measure.restrict_restrict (hA i hi), inter_eq_left.mpr (hsub i hi)]
  simpa only [Finset.sum_congr rfl heq] using h

open Classical in
/-- A finite cover and bounded overlap of enlarged sets turn local error/energy
estimates into a global estimate. Only the enlarged sets and energy are required
measurable; the nonnegative target integrand may be arbitrary. -/
theorem setLIntegral_le_of_local_estimates_and_bounded_overlap
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (A V : ι → Set X) (hV : ∀ i ∈ s, MeasurableSet (V i))
    {K U : Set X} (hcover : K ⊆ ⋃ i ∈ s, A i)
    (hAV : ∀ i ∈ s, A i ⊆ V i) (hVU : ∀ i ∈ s, V i ⊆ U)
    (f g : X → ℝ≥0∞) (hg : Measurable g) {N e δ : ℝ≥0∞}
    (hover : ∀ x, ((s.filter (fun i => x ∈ V i)).card : ℝ≥0∞) ≤ N)
    (hlocal : ∀ i ∈ s, ∫⁻ x in A i, f x ∂μ ≤
      e * μ (A i) + δ * ∫⁻ x in V i, g x ∂μ) :
    ∫⁻ x in K, f x ∂μ ≤ e * N * μ U + δ * N * ∫⁻ x in U, g x ∂μ := by
  have hvol : ∑ i ∈ s, μ (A i) ≤ N * μ U := by
    calc
      _ ≤ ∑ i ∈ s, μ (V i) := Finset.sum_le_sum fun i hi => measure_mono (hAV i hi)
      _ ≤ N * μ U := by
        have hh := sum_setLIntegral_le_of_bounded_overlap_subset μ s V hV hVU
          (f := fun _ => 1) measurable_const hover
        simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using hh
  have hgrad := sum_setLIntegral_le_of_bounded_overlap_subset μ s V hV hVU hg hover
  have hcovered : ∫⁻ x in K, f x ∂μ ≤ ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
    apply (lintegral_mono_set hcover).trans
    simp only [← Finset.mem_coe, biUnion_eq_iUnion]
    have hh := lintegral_iUnion_le (fun i : (s : Set ι) => A i) f (μ := μ)
    rw [Finset.tsum_subtype' s (fun i => ∫⁻ x in A i, f x ∂μ)] at hh
    exact hh
  calc
    _ ≤ ∑ i ∈ s, (e * μ (A i) + δ * ∫⁻ x in V i, g x ∂μ) :=
      hcovered.trans (Finset.sum_le_sum hlocal)
    _ = e * (∑ i ∈ s, μ (A i)) + δ * (∑ i ∈ s, ∫⁻ x in V i, g x ∂μ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ e * (N * μ U) + δ * (N * ∫⁻ x in U, g x ∂μ) :=
      add_le_add (mul_le_mul' le_rfl hvol) (mul_le_mul' le_rfl hgrad)
    _ = _ := by rw [mul_assoc, mul_assoc]
end MeasureTheory
