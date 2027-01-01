/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Finite resolvent identities for actual integral kernels

A jointly measurable uniformly bounded real kernel on a finite measure space
has measurable bounded left-recursive integral iterates. The finite alternating
sum satisfies its resolvent cancellation identity, with all required product
integrability derived from the input bound.

The integration is actual Bochner integration. No causal order, factorial
estimate, infinite sum, or kernel regularity is asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open MeasureTheory Set

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Actual left-recursive scalar-kernel iterates, with the zero index equal to one factor. -/
def leftKernelIterate (E : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => E
  | n + 1 => fun x y => ∫ z, E x z * leftKernelIterate E n z y ∂μ

/-- Joint measurability and a uniform geometric bound for the actual left iterates.
This coarse finite-measure bound does not use a causal time ordering. -/
theorem leftKernelIterate_measurable_norm_le [IsFiniteMeasure μ]
    (E : X → X → ℝ) (hE : Measurable (Function.uncurry E))
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x y, ‖E x y‖ ≤ A) (n : ℕ) :
    Measurable (Function.uncurry (leftKernelIterate μ E n)) ∧
      ∀ x y, ‖leftKernelIterate μ E n x y‖ ≤ A * (A * μ.real univ) ^ n := by
  induction n with
  | zero => exact ⟨hE, by simpa [leftKernelIterate] using hbound⟩
  | succ n ih =>
    have hm : Measurable (fun p : (X × X) × X =>
        E p.1.1 p.2 * leftKernelIterate μ E n p.2 p.1.2) :=
      (hE.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.1.comp (measurable_snd.prodMk measurable_fst.snd))
    refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable, ?_⟩
    intro x y
    have hb : ∀ z, ‖E x z * leftKernelIterate μ E n z y‖ ≤
        A * (A * (A * μ.real univ) ^ n) := by
      intro z
      rw [norm_mul]
      exact mul_le_mul (hbound x z) (ih.2 z y) (norm_nonneg _) hA
    have hi := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
    calc
      ‖leftKernelIterate μ E (n + 1) x y‖ ≤
          (A * (A * (A * μ.real univ) ^ n)) * μ.real univ := hi
      _ = A * (A * μ.real univ) ^ (n + 1) := by ring

/-- Finite resolvent cancellation for actual scalar kernels. Measurability and a
uniform bound on the initial kernel produce all integrability required by the proof. -/
theorem leftKernelIterate_finite_resolvent [IsFiniteMeasure μ]
    (E : X → X → ℝ) (hE : Measurable (Function.uncurry E))
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x y, ‖E x y‖ ≤ A)
    (N : ℕ) (x y : X) :
    E x y + (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * leftKernelIterate μ E n x y) +
      (∫ z, E x z * (∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (n + 1) * leftKernelIterate μ E n z y) ∂μ) =
      (-1 : ℝ) ^ N * leftKernelIterate μ E N x y := by
  have hint (n : ℕ) : Integrable (fun z => E x z * leftKernelIterate μ E n z y) μ := by
    obtain ⟨hm, hb⟩ := leftKernelIterate_measurable_norm_le μ E hE A hA hbound n
    have hmeas : Measurable (fun z => E x z * leftKernelIterate μ E n z y) :=
      (hE.comp (measurable_const.prodMk measurable_id)).mul
        (hm.comp (measurable_id.prodMk measurable_const))
    apply (integrable_const (A * (A * (A * μ.real univ) ^ n))).mono'
      hmeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z => by
      rw [norm_mul]
      exact mul_le_mul (hbound x z) (hb z y) (norm_nonneg _) hA)
  have hconv : (∫ z, E x z * (∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (n + 1) * leftKernelIterate μ E n z y) ∂μ) =
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * leftKernelIterate μ E (n + 1) x y := by
    simp_rw [Finset.mul_sum, mul_left_comm (E x _)]
    rw [integral_finsetSum _ (fun n _ => (hint n).const_mul _)]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_const_mul]
    rfl
  rw [hconv]
  clear hconv
  induction N with
  | zero => simp [leftKernelIterate]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [pow_succ] at *
    linear_combination ih

end MeasureTheory
