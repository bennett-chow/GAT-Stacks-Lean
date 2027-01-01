/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Essentially bounded real multipliers on Lp

The existing Holder operator supplies a continuous linear multiplier with its
actual pointwise representative. Real L2 symmetry, reciprocal pairings, and
bounds on the support of the input are recorded for weighted heat estimates.
-/
noncomputable section
open Filter
open scoped ENNReal InnerProductSpace
namespace MeasureTheory.MemLp
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {φ : α → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def mulLp (hφ : MemLp φ ∞ μ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ p p (hφ.toLp φ)

theorem coeFn_mulLp (hφ : MemLp φ ∞ μ) (u : Lp ℝ p μ) :
    (hφ.mulLp u : α → ℝ) =ᵐ[μ] fun x => φ x * u x := by
  have hh := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (hφ.toLp φ) u
  filter_upwards [hh, hφ.coeFn_toLp] with x hx hφx
  change hφ.mulLp u x = _ at hx ⊢
  simpa only [ContinuousLinearMap.mul_apply', hφx] using hx

omit [Fact (1 ≤ p)] in
theorem inner_mulLp (hφ : MemLp φ ∞ μ) (u v : Lp ℝ 2 μ) :
    ⟪hφ.mulLp u, v⟫_ℝ = ⟪u, hφ.mulLp v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_mulLp u, hφ.coeFn_mulLp v] with x hu hv
  simp only [hu, hv, RCLike.inner_apply, conj_trivial]
  ring

theorem norm_mulLp_le_on_support (hφ : MemLp φ ∞ μ) (u : Lp ℝ p μ)
    {C : ℝ} (hbound : ∀ᵐ x ∂μ, u x ≠ 0 → |φ x| ≤ C) :
    ‖hφ.mulLp u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hφ.coeFn_mulLp u, hbound] with x hx hb
  rw [hx, norm_mul, Real.norm_eq_abs]
  by_cases hu : u x = 0
  · simp only [hu, norm_zero, mul_zero, le_refl]
  · exact mul_le_mul_of_nonneg_right (hb hu) (norm_nonneg _)

omit [Fact (1 ≤ p)] in
theorem inner_mulLp_mulLp {ψ : α → ℝ} (hφ : MemLp φ ∞ μ) (hψ : MemLp ψ ∞ μ)
    (hinv : ∀ᵐ x ∂μ, φ x * ψ x = 1) (u v : Lp ℝ 2 μ) :
    ⟪hφ.mulLp u, hψ.mulLp v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_mulLp u, hψ.coeFn_mulLp v, hinv] with x hu hv hi
  simp only [hu, hv, RCLike.inner_apply, conj_trivial]
  calc
    ψ x * v x * (φ x * u x) = (φ x * ψ x) * (v x * u x) := by ring
    _ = v x * u x := by rw [hi, one_mul]
end MeasureTheory.MemLp
