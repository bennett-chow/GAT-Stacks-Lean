import Continuation.DiracIndexCoefficient.PolynomialShift
import Continuation.DiracDiagonalParametrix.ScalarNormalization

/-! Exact coefficient extraction from a constant four-dimensional Gaussian asymptotic. -/
noncomputable section
open Filter
open scoped Topology
namespace GaussianFourier

/-- A constant with a vanishing Gaussian-polynomial remainder has zero zeroth and first
coefficients, and equals the normalized second coefficient. -/
theorem constant_gaussian4_coefficients (A : ℕ → ℝ) (N : ℕ) (v : ℝ)
    (h : Tendsto (fun t : ℝ => v - (4 * Real.pi * t) ^ (-2 : ℝ) *
      ∑ k ∈ Finset.range (N + 3), t ^ k * A k) (𝓝[>] 0) (𝓝 0)) :
    A 0 = 0 ∧ A 1 = 0 ∧ v = (4 * Real.pi) ^ (-2 : ℝ) * A 2 := by
  let c : ℝ := (4 * Real.pi) ^ (-2 : ℝ)
  let P₀ : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 3), t ^ k * A k
  let P₁ : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 2), t ^ k * A (k + 1)
  let P₂ : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), t ^ k * A (k + 2)
  let R : ℝ → ℝ := fun t => v - (4 * Real.pi * t) ^ (-2 : ℝ) * P₀ t
  have hc : c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hR : Tendsto (fun t => v - R t) (𝓝[>] 0) (𝓝 v) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub h
  have hP₀ : Tendsto P₀ (𝓝[>] 0) (𝓝 (A 0)) :=
    Polynomial.tendsto_sum_range_pow_mul A (N + 2)
  have hP₁ : Tendsto P₁ (𝓝[>] 0) (𝓝 (A 1)) :=
    Polynomial.tendsto_sum_range_pow_mul (fun k => A (k + 1)) (N + 1)
  have hP₂ : Tendsto P₂ (𝓝[>] 0) (𝓝 (A 2)) :=
    Polynomial.tendsto_sum_range_pow_mul (fun k => A (k + 2)) N
  have hs₀ (t : ℝ) : P₀ t = A 0 + t * P₁ t :=
    Polynomial.sum_range_pow_mul_shift A (N + 2) t
  have hs₁ (t : ℝ) : P₁ t = A 1 + t * P₂ t :=
    Polynomial.sum_range_pow_mul_shift (fun k => A (k + 1)) (N + 1) t
  have he₀ (t : ℝ) (ht0 : 0 < t) : c * P₀ t = t ^ 2 * (v - R t) := by
    have hs := Real.sq_mul_gaussian4 ht0
    dsimp only [R]
    calc
      c * P₀ t = (t ^ 2 * (4 * Real.pi * t) ^ (-2 : ℝ)) * P₀ t := by rw [hs]
      _ = _ := by ring
  have hz₀ : Tendsto (fun t => c * P₀ t) (𝓝[>] 0) (𝓝 0) := by
    have hh := (ht.pow 2).mul hR
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    exact (he₀ t ht0).symm
  have h₀ : A 0 = 0 := (mul_eq_zero.mp
    (tendsto_nhds_unique (hP₀.const_mul c) hz₀)).resolve_left hc
  have he₁ (t : ℝ) (ht0 : 0 < t) : c * P₁ t = t * (v - R t) := by
    apply mul_left_cancel₀ ht0.ne'
    calc
      t * (c * P₁ t) = c * P₀ t := by rw [hs₀, h₀]; ring
      _ = t * (t * (v - R t)) := by rw [he₀ t ht0]; ring
  have hz₁ : Tendsto (fun t => c * P₁ t) (𝓝[>] 0) (𝓝 0) := by
    have hh := ht.mul hR
    simp only [zero_mul] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    exact (he₁ t ht0).symm
  have h₁ : A 1 = 0 := (mul_eq_zero.mp
    (tendsto_nhds_unique (hP₁.const_mul c) hz₁)).resolve_left hc
  have he₂ (t : ℝ) (ht0 : 0 < t) : c * P₂ t = v - R t := by
    apply mul_left_cancel₀ ht0.ne'
    calc
      t * (c * P₂ t) = c * P₁ t := by rw [hs₁, h₁]; ring
      _ = t * (v - R t) := he₁ t ht0
  have hv : Tendsto (fun t => c * P₂ t) (𝓝[>] 0) (𝓝 v) := by
    apply hR.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    exact (he₂ t ht0).symm
  exact ⟨h₀, h₁, (tendsto_nhds_unique (hP₂.const_mul c) hv).symm⟩

end GaussianFourier

namespace GaussianFourier

/-- The same exact coefficients follow from a uniform linear remainder on (0,1]. -/
theorem constant_gaussian4_coefficients_of_linear_remainder (A : ℕ → ℝ) (N : ℕ) (v C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖v - (4 * Real.pi * t) ^ (-2 : ℝ) *
        ∑ k ∈ Finset.range (N + 3), t ^ k * A k‖ ≤ C * t) :
    A 0 = 0 ∧ A 1 = 0 ∧ v = (4 * Real.pi) ^ (-2 : ℝ) * A 2 := by
  apply constant_gaussian4_coefficients A N v
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) ?_
    (by simpa using ht.const_mul C)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with t (ht0 : 0 < t) ht1
  exact h t ht0 ht1.le

end GaussianFourier
