/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import HarmonicMaps.MeasureTheory.KernelImageBound

/-!
# Deficient-rank images in arbitrary codimension

The actual derivative within the set is used. No global Lipschitz hypothesis,
measurability of the set, area formula, or desired image-null premise is required.

## Attribution and license of the adapted proof

The partition and exhaustion portion of this file, from the private
`hausdorffMeasure_image_le_of_noninjective_derivative_bounded` proof through
`hausdorffMeasure_image_eq_zero_of_noninjective_fderivWithin`, is adapted from
Sébastien Gouëzel's Mathlib `MeasureTheory/Function/Jacobian.lean`
(`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` and its bounded lemma).
That adapted portion retains its Apache-2.0 license; the project-header notice
does not replace or restrict that license. The complete upstream license is
preserved in `LICENSES/mathlib-Apache-2.0.txt`. Original notice:

Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib LICENSE.
Authors: Sébastien Gouëzel

The kernel-contraction Hausdorff estimate is the new arbitrary-codimension input.
-/

section

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology Function
noncomputable section

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

omit [SecondCountableTopology F] in
private lemma exists_pos_approximation_radius_for_hausdorff_image
    (A : E →L[ℝ] F) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ t : ℝ≥0, 0 < t ∧ ∀ (S : Set E) (f : E → F),
      ApproximatesLinearOn f A S t → ¬Function.Injective A →
      (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F) (f '' S) ≤
        (ε : ℝ≥0∞) * (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) S := by
  let C : ℝ≥0 := (‖A‖₊ + 2) ^ Module.finrank ℝ E
  have hC : 0 < C := pow_pos (by positivity) _
  let t : ℝ≥0 := min 1 (ε / C)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hε hC)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hcoef : C * t ≤ ε := by
    simpa only [mul_comm] using (le_div_iff₀ hC).mp (min_le_right 1 (ε / C))
  refine ⟨t, ht, fun S f hf hA => ?_⟩
  have hcoefE : ((‖A‖₊ + 2 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E * t ≤ ε := by
    simpa only [C, ENNReal.coe_mul, ENNReal.coe_pow] using
      (ENNReal.coe_le_coe.mpr hcoef)
  exact (hf.hausdorffMeasure_image_le_of_noninjective ht ht1 hA).trans
    (mul_le_mul' hcoefE le_rfl)

private lemma hausdorffMeasure_image_le_of_noninjective_derivative_bounded
    {f : E → F} {f' : E → E →L[ℝ] F} {S : Set E}
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hcrit : ∀ x ∈ S, ¬Function.Injective (f' x))
    (R : ℝ) (hS : S ⊆ closedBall 0 R) {ε : ℝ≥0} (hε : 0 < ε) :
    (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F) (f '' S) ≤
      (ε : ℝ≥0∞) *
        (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (closedBall 0 R) := by
  rcases eq_empty_or_nonempty S with rfl | hSne
  · simp only [image_empty, measure_empty, zero_le]
  choose δ hδ hbound using
    fun A : E →L[ℝ] F => exists_pos_approximation_radius_for_hausdorff_image A hε
  obtain ⟨t, A, hdisj, hmeas, hcover, happ, hwitness⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f S f' hf'
      δ (fun A => (hδ A).ne')
  calc
    _ ≤ (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
        (⋃ n, f '' (S ∩ t n)) := by
      apply measure_mono
      rw [← image_iUnion, ← inter_iUnion]
      exact image_mono (subset_inter Subset.rfl hcover)
    _ ≤ ∑' n, (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
        (f '' (S ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ε : ℝ≥0∞) *
        (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (S ∩ t n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      obtain ⟨y, hy, hAy⟩ := hwitness hSne n
      apply hbound (A n) _ f (happ n)
      simpa only [hAy] using hcrit y hy
    _ ≤ (ε : ℝ≥0∞) * ∑' n,
        (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E)
          (closedBall 0 R ∩ t n) := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro n
      exact measure_mono (inter_subset_inter_left _ hS)
    _ = (ε : ℝ≥0∞) *
        (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E)
          (⋃ n, closedBall 0 R ∩ t n) := by
      rw [measure_iUnion]
      · exact pairwise_disjoint_mono hdisj fun n => inter_subset_right
      · intro n
        exact measurableSet_closedBall.inter (hmeas n)
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono (by
      rw [← inter_iUnion]
      exact inter_subset_left))

/-- An actual derivative within a set, deficient in the dimension of its domain
at every point, has Hausdorff-null image in that dimension, in arbitrary
codimension. No measurability or global Lipschitz assumption is imposed on the set. -/
theorem hausdorffMeasure_image_eq_zero_of_noninjective_fderivWithin
    {f : E → F} {f' : E → E →L[ℝ] F} {S : Set E}
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hcrit : ∀ x ∈ S, ¬Function.Injective (f' x)) :
    (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F) (f '' S) = 0 := by
  suffices hbounded : ∀ R : ℝ,
      (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
        (f '' (S ∩ closedBall 0 R)) = 0 by
    rw [← nonpos_iff_eq_zero, ← iUnion_inter_closedBall_nat S 0]
    calc
      _ ≤ ∑' n : ℕ, (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
          (f '' (S ∩ closedBall 0 n)) := by
        rw [image_iUnion]
        exact measure_iUnion_le _
      _ ≤ 0 := by simp only [hbounded, tsum_zero, le_refl]
  intro R
  have hsmall : ∀ ε : ℝ≥0, 0 < ε →
      (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
          (f '' (S ∩ closedBall 0 R)) ≤
        (ε : ℝ≥0∞) *
          (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (closedBall 0 R) := by
    intro ε hε
    exact hausdorffMeasure_image_le_of_noninjective_derivative_bounded
      (fun x hx => (hf' x hx.1).mono inter_subset_left)
      (fun x hx => hcrit x hx.1) R inter_subset_right hε
  have hlimit : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) *
      (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (closedBall 0 R))
      (𝓝[>] 0) (𝓝 0) := by
    have hfull : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) *
        (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (closedBall 0 R))
        (𝓝 0) (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) *
          (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (closedBall 0 R))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 tendsto_id)
        (Or.inr measure_closedBall_lt_top.ne)
    simpa only [ENNReal.coe_zero, zero_mul] using
      hfull.mono_left nhdsWithin_le_nhds
  rw [← nonpos_iff_eq_zero]
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hsmall ε hε

/-- The image of the differentiable, deficient-rank parameter points is null
for Hausdorff measure in the dimension of the parameter domain. -/
theorem hausdorffMeasure_image_critical_eq_zero (f : E → F) :
    (hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
      (f '' {x | DifferentiableAt ℝ f x ∧
        ¬Function.Injective (fderiv ℝ f x)}) = 0 := by
  apply hausdorffMeasure_image_eq_zero_of_noninjective_fderivWithin
    (f' := fun x => fderiv ℝ f x)
  · intro x hx
    exact hx.1.hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    exact hx.2

end MeasureTheory.Measure

end

end
