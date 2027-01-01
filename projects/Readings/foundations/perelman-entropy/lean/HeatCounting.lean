/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting functions observed through heat

Two ways of bounding the size of a finite family. The first uses Bessel's
inequality on a restricted kernel. The second uses a change of probability
law. The heat equation and its geometric estimates belong to the written proof.
-/
namespace RicciFlow.Bamler

open MeasureTheory
open scoped InnerProductSpace

/-- Removing two small tails in a normed space leaves a definite norm. -/
-- BEGIN READER heat_truncation_lower_bound
theorem heat_truncation_lower_bound {E : Type*} [NormedAddCommGroup E]
    (full cut : E) (a b : ℝ) (h : 3 / 4 ≤ ‖full‖ ^ 2)
    (ht : ‖full - cut‖ ≤ a + b) (ha : a ≤ 1 / 8) (hb : b ≤ 1 / 8) :
    1 / 4 ≤ ‖cut‖ ^ 2 := by
  have h₀ : 3 / 4 ≤ ‖full‖ := by nlinarith [norm_nonneg full]
  have h₁ : 1 / 2 ≤ ‖cut‖ := by linarith [norm_sub_norm_le full cut]
  nlinarith
-- END READER heat_truncation_lower_bound

/-- Integrate the finite Bessel inequality and count observations with a common lower bound. -/
-- BEGIN READER count_by_integrated_bessel
theorem count_by_integrated_bessel {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (v : ι → E) (hv : Orthonormal ℝ v) (k : X → E)
    (hk : Integrable (fun x => ‖k x‖ ^ 2) μ)
    (hi : ∀ i, Integrable (fun x => ‖⟪v i, k x⟫_ℝ‖ ^ 2) μ)
    (c : ℝ) (hc : ∀ i, c ≤ ∫ x, ‖⟪v i, k x⟫_ℝ‖ ^ 2 ∂μ) :
    Fintype.card ι * c ≤ ∫ x, ‖k x‖ ^ 2 ∂μ := by
  let f (i : ι) (x : X) := ‖⟪v i, k x⟫_ℝ‖ ^ 2
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ => hi i
  calc
    Fintype.card ι * c = ∑ _i : ι, c := by simp
    _ ≤ ∑ i : ι, ∫ x, f i x ∂μ := Finset.sum_le_sum fun i _ => hc i
    _ = ∫ x, ∑ i : ι, f i x ∂μ := (integral_finsetSum _ hf).symm
    _ ≤ ∫ x, ‖k x‖ ^ 2 ∂μ :=
      integral_mono (integrable_finsetSum _ hf) hk fun x => hv.sum_inner_products_le (k x)
-- END READER count_by_integrated_bessel

/-- Use exactly the same entropy reference in the two factors. -/
-- BEGIN READER cancel_reference_entropy
theorem cancel_reference_entropy (k V U A B N : ℝ) (h : k / 4 ≤ V * U)
    (hu : 0 ≤ U) (ha : 0 ≤ A)
    (hv : V ≤ A * Real.exp N) (hb : U ≤ B * Real.exp (-N)) : k ≤ 4 * A * B := by
  have h₁ := h.trans (mul_le_mul hv hb hu (mul_nonneg ha (Real.exp_pos N).le))
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h₁
  linarith
-- END READER cancel_reference_entropy

/-- A directional score estimate gives a Gaussian moment bound after exponential testing. -/
-- BEGIN READER log_moment_from_score
theorem log_moment_from_score (p H r t : ℝ) (ht : 0 < t) (hH : 0 ≤ H)
    (hp : t * p ^ 2 ≤ r ^ 2 * H) :
    p - H ≤ r ^ 2 / (4 * t) := by
  have hh : 0 ≤ r ^ 2 * H - t * p ^ 2 := sub_nonneg.mpr hp
  rw [le_div_iff₀ (by positivity : 0 < 4 * t)]
  by_cases h : H = 0
  · rw [h, mul_zero] at hp
    have : p = 0 := by
      by_contra hne
      exact (not_lt.mpr hp) (mul_pos ht (sq_pos_of_ne_zero hne))
    simp [this, h, sq_nonneg]
  have hpos := lt_of_le_of_ne hH (Ne.symm h)
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hh, mul_nonneg ht.le (sq_nonneg (p - 2 * H))]
-- END READER log_moment_from_score

/-- Change measure using two tangent lines of the convex entropy function. -/
-- BEGIN READER observation_entropy_bound
theorem observation_entropy_bound (h k a g : ℝ) (hh : 0 < h) (hk : 0 < k)
    (ha : 0 ≤ a) (hg : a ≤ g) :
    a * h * Real.log k ≤ g * (h * Real.log h - h + 1) + (k - 1) * a := by
  have tangent : ∀ x : ℝ, 0 < x → 0 ≤ x * Real.log x - x + 1 := by
    intro x hx
    have he := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at he
    linarith
  have h₁ := tangent h hh
  have h₂ := mul_nonneg hk.le (tangent (h / k) (div_pos hh hk))
  rw [Real.log_div hh.ne' hk.ne'] at h₂
  field_simp at h₂
  nlinarith only [mul_nonneg ha h₂, mul_nonneg (sub_nonneg.mpr hg) h₁]
-- END READER observation_entropy_bound

end RicciFlow.Bamler
