/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Finite composition of nonnegative kernel densities

Each intermediate vertex uses its own measure. The number n counts the
intermediate variables, so there are n+1 factors and the zero case is one factor.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- The actual iterated integral of n+1 nonnegative kernel factors against
the supplied measures at the n intermediate vertices. -/
def kernelChainDensity (μ : ℕ → Measure X) (F : ℕ → X → X → ℝ≥0∞) : ℕ → X → X → ℝ≥0∞
  | 0, x, y => F 0 x y
  | n + 1, x, y => ∫⁻ z, F 0 x z *
      kernelChainDensity (fun i => μ (i + 1)) (fun i => F (i + 1)) n z y ∂μ 1

/-- Joint measurability of the actual composed density follows from the
joint measurability of its factors and Tonelli's parameter theorem. -/
theorem measurable_kernelChainDensity (μ : ℕ → Measure X) [∀ i, SFinite (μ i)]
    (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i))) :
    Measurable (Function.uncurry (kernelChainDensity μ F n)) := by
  induction n generalizing μ F with
  | zero => exact hF 0 le_rfl
  | succ n ih =>
    have ht := ih (fun i => μ (i + 1)) (fun i => F (i + 1)) (fun i hi => hF (i + 1)
      (Nat.succ_le_succ hi))
    have hm : Measurable (fun p : (X × X) × X => F 0 p.1.1 p.2 *
        kernelChainDensity (fun i => μ (i + 1)) (fun i => F (i + 1)) n p.2 p.1.2) :=
      ((hF 0 (Nat.zero_le _)).comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ht.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hm.lintegral_prod_right'

/-- A common column integral bound propagates through the entire chain,
including its free left endpoint, with exactly one factor per edge. -/
theorem lintegral_kernelChainDensity_left_le (μ : ℕ → Measure X) [∀ i, SFinite (μ i)]
    (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i)))
    (A : ℝ≥0∞) (hA : ∀ i ≤ n, ∀ y, ∫⁻ x, F i x y ∂μ i ≤ A) (y : X) :
    (∫⁻ x, kernelChainDensity μ F n x y ∂μ 0) ≤ A ^ (n + 1) := by
  induction n generalizing μ F with
  | zero => simpa only [kernelChainDensity, Nat.zero_add, pow_one] using hA 0 le_rfl y
  | succ n ih =>
    let G := kernelChainDensity (fun i => μ (i + 1)) (fun i => F (i + 1)) n
    have hG := measurable_kernelChainDensity (fun i => μ (i + 1))
      (fun i => F (i + 1)) n (fun i hi => hF (i + 1) (Nat.succ_le_succ hi))
    have hGy : Measurable (fun z => G z y) := hG.comp (measurable_id.prodMk measurable_const)
    have hm : Measurable (Function.uncurry (fun x z => F 0 x z * G z y)) :=
      (hF 0 (Nat.zero_le _)).mul (hGy.comp measurable_snd)
    change (∫⁻ x, ∫⁻ z, F 0 x z * G z y ∂μ 1 ∂μ 0) ≤ _
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc
      _ ≤ ∫⁻ z, A * G z y ∂μ 1 := by
        apply lintegral_mono
        intro z
        change (∫⁻ x, F 0 x z * G z y ∂μ 0) ≤ A * G z y
        have hz : Measurable (fun x => F 0 x z) :=
          (hF 0 (Nat.zero_le _)).comp (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const (G z y) hz]
        exact mul_le_mul (hA 0 (Nat.zero_le _) z) le_rfl bot_le bot_le
      _ = A * ∫⁻ z, G z y ∂μ 1 := lintegral_const_mul A hGy
      _ ≤ A * A ^ (n + 1) := mul_le_mul le_rfl
        (ih (fun i => μ (i + 1)) (fun i => F (i + 1))
          (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) (fun i hi => hA (i + 1) (Nat.succ_le_succ
            hi))) bot_le bot_le
      _ = _ := (pow_succ' A (n + 1)).symm

/-- Removing one edge from a chain leaves exactly n row or column integrals.
The bound uses the original measures at each intermediate vertex. -/
theorem kernelChainDensity_update_one_le (μ : ℕ → Measure X) [∀ i, SFinite (μ i)]
    (F : ℕ → X → X → ℝ≥0∞) (n : ℕ)
    (hF : ∀ i ≤ n, Measurable (Function.uncurry (F i)))
    (A : ℝ≥0∞) (hrow : ∀ i < n, ∀ x, ∫⁻ y, F i x y ∂μ (i + 1) ≤ A)
    (hcol : ∀ i, 0 < i → i ≤ n → ∀ y, ∫⁻ x, F i x y ∂μ i ≤ A)
    (j : ℕ) (hj : j ≤ n) (x y : X) :
    kernelChainDensity μ (Function.update F j (fun _ _ => 1)) n x y ≤ A ^ n := by
  induction n generalizing μ F j x with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simp only [kernelChainDensity, Function.update_self, pow_zero, le_refl]
  | succ n ih =>
    cases j with
    | zero =>
      have he : (fun i => Function.update F 0 (fun _ _ => 1) (i + 1)) =
          (fun i => F (i + 1)) := by
        funext i
        simp only [Function.update_of_ne (Nat.succ_ne_zero i)]
      simp only [kernelChainDensity, Function.update_self, one_mul, he]
      exact lintegral_kernelChainDensity_left_le (fun i => μ (i + 1))
        (fun i => F (i + 1)) n (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) A
          (fun i hi => hcol (i + 1) (Nat.succ_pos _) (Nat.succ_le_succ hi)) y
    | succ j =>
      have he : (fun i => Function.update F (j + 1) (fun _ _ => 1) (i + 1)) =
          Function.update (fun i => F (i + 1)) j (fun _ _ => 1) := by
        funext i
        simp only [Function.update_apply, Nat.add_right_cancel_iff]
      simp only [kernelChainDensity, Function.update_of_ne (Nat.zero_ne_add_one j), he]
      have ht (z : X) := ih (fun i => μ (i + 1)) (fun i => F (i + 1))
        (fun i hi => hF (i + 1) (Nat.succ_le_succ hi)) (fun i hi => hrow (i + 1) (Nat.succ_lt_succ
          hi))
        (fun i _ hi => hcol (i + 1) (Nat.succ_pos _) (Nat.succ_le_succ hi))
        j (Nat.le_of_succ_le_succ hj) z
      calc
        _ ≤ ∫⁻ z, F 0 x z * A ^ n ∂μ 1 := by
          apply lintegral_mono
          intro z
          exact mul_le_mul le_rfl (ht z) bot_le bot_le
        _ = (∫⁻ z, F 0 x z ∂μ 1) * A ^ n := by
          have hf : Measurable (fun z => F 0 x z) :=
            (hF 0 (Nat.zero_le _)).comp (measurable_const.prodMk measurable_id)
          exact lintegral_mul_const _ hf
        _ ≤ A * A ^ n := mul_le_mul (hrow 0 (Nat.succ_pos n) x) le_rfl bot_le bot_le
        _ = A ^ (n + 1) := (pow_succ' A n).symm

end MeasureTheory
