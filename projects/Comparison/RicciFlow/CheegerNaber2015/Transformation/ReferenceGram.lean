/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Transfer of a Gram estimate from a reference measure

In the induction in Cheeger--Naber, Section 3.2, a different coordinate matrix
may normalize the prefix on each ball. The original prefix is normalized on
one reference ball. The two estimates below eliminate the resulting unknown
constant Gram matrix on a larger ball.
-/

open scoped ENNReal Matrix.Norms.Operator
open MeasureTheory

namespace MeasureTheory

/-- Compare errors around two constants by integrating the triangle inequality
on a dominated reference probability. Only the reference error needs to be
measurable. -/
theorem lintegral_edist_le_reference_add {X Y : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace Y] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : X → Y) (a b : Y) {D : ℝ≥0∞}
    (hν : ν ≤ D • μ) (hf : AEMeasurable (fun x => edist (f x) a) ν) :
    (∫⁻ x, edist (f x) a ∂μ) ≤ (∫⁻ x, edist (f x) a ∂ν) +
      (1 + D) * ∫⁻ x, edist (f x) b ∂μ := by
  have href : edist b a ≤ (∫⁻ x, edist (f x) a ∂ν) + D * ∫⁻ x, edist (f x) b ∂μ := calc
    edist b a = ∫⁻ _ : X, edist b a ∂ν := by simp
    _ ≤ ∫⁻ x, edist (f x) b + edist (f x) a ∂ν :=
      lintegral_mono fun x => by simpa only [edist_comm b (f x)] using edist_triangle b (f x) a
    _ = (∫⁻ x, edist (f x) b ∂ν) + ∫⁻ x, edist (f x) a ∂ν := lintegral_add_right' _ hf
    _ ≤ (∫⁻ x, edist (f x) b ∂(D • μ)) + ∫⁻ x, edist (f x) a ∂ν := by
      exact add_le_add (lintegral_mono' hν le_rfl) le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul, add_comm]
  calc
    _ ≤ ∫⁻ x, edist (f x) b + edist b a ∂μ := lintegral_mono fun x => edist_triangle (f x) b a
    _ = (∫⁻ x, edist (f x) b ∂μ) + edist b a := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]; simp
    _ ≤ _ := by
      rw [add_mul, one_mul]
      simpa only [add_assoc, add_comm, add_left_comm] using
        add_le_add_right href (∫⁻ x, edist (f x) b ∂μ)

end MeasureTheory

namespace Matrix

/-- The integral of the row-sum norm is bounded by the sum of the entrywise
integrals. This lets scalar splitting errors control an entire Gram field. -/
theorem lintegral_opEnorm_le_sum_entries {X k l : Type*} [MeasurableSpace X]
    [Fintype k] [Fintype l] (μ : Measure X) (F : X → Matrix k l ℝ)
    (hf : ∀ i j, AEMeasurable (fun x => ‖F x i j‖ₑ) μ) :
    (∫⁻ x, ‖F x‖ₑ ∂μ) ≤ ∑ i, ∑ j, ∫⁻ x, ‖F x i j‖ₑ ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ x, ∑ i, ∑ j, ‖F x i j‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      simp only [enorm_eq_nnnorm, linfty_opNNNorm_def, ← ENNReal.ofNNReal_finsetSum,
        ENNReal.coe_le_coe]
      exact Finset.sup_le fun i hi =>
        Finset.single_le_sum (f := fun a => ∑ j, ‖F x a j‖₊) (fun _ _ => zero_le) hi
    _ = _ := by
      rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => hf i j]
      exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum' _ fun j _ => hf i j

/-- Each entry has extended norm bounded by the row-sum operator norm. -/
theorem enorm_entry_le_opEnorm {k l : Type*} [Fintype k] [Fintype l]
    (A : Matrix k l ℝ) (i : k) (j : l) : ‖A i j‖ₑ ≤ ‖A‖ₑ := by
  classical
  simp only [enorm_eq_nnnorm, linfty_opNNNorm_def, ENNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun a => ∑ j, ‖A a j‖₊) (Finset.mem_univ i))

/-- The change of a matrix congruence is bounded by the product of the two
row-sum operator norms of its factors. -/
theorem enorm_congruence_sub_le {k : Type*} [Fintype k]
    (C H K : Matrix k k ℝ) :
    ‖C * H * Cᵀ - C * K * Cᵀ‖ₑ ≤ (‖C‖ₑ * ‖Cᵀ‖ₑ) * ‖H - K‖ₑ := by
  classical
  rw [← sub_mul, ← mul_sub]
  simp only [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  calc
    _ ≤ (‖C‖₊ * ‖H - K‖₊) * ‖Cᵀ‖₊ :=
      (nnnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (nnnorm_mul_le _ _) zero_le)
    _ = _ := by ac_rfl

/-- For a Gram field `H` of normalized coordinates, `C * H * Cᵀ` is the
Gram field in the original coordinates. Its error on a larger ball is bounded
by its reference-ball error and the normalized-coordinate error thereon and
on the larger ball. No convergence of coordinate matrices is needed. -/
theorem lintegral_congruence_sub_one_le_reference {X k : Type*} [MeasurableSpace X]
    [Fintype k] [DecidableEq k] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (H : X → Matrix k k ℝ) (C : Matrix k k ℝ) {D : ℝ≥0∞}
    (hν : ν ≤ D • μ) (hH : AEMeasurable (fun x => ‖C * H x * Cᵀ - 1‖ₑ) ν) :
    (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂μ) ≤ (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂ν) +
      (1 + D) * (‖C‖ₑ * ‖Cᵀ‖ₑ) * ∫⁻ x, ‖H x - 1‖ₑ ∂μ := by
  have herr := lintegral_edist_le_reference_add μ ν (fun x => C * H x * Cᵀ)
    1 (C * Cᵀ) hν (by simpa only [edist_eq_enorm_sub] using hH)
  simp only [edist_eq_enorm_sub] at herr
  apply herr.trans
  rw [mul_assoc (1 + D)]
  gcongr
  calc
    _ ≤ ∫⁻ x, (‖C‖ₑ * ‖Cᵀ‖ₑ) * ‖H x - 1‖ₑ ∂μ :=
      lintegral_mono fun x => by simpa only [mul_one] using enorm_congruence_sub_le C (H x) 1
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))

end Matrix
