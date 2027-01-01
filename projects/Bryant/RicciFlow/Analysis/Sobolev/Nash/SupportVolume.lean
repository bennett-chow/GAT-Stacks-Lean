/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # The exact support volume in the L1-L2 comparison -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Sobolev

/-- Cauchy-Schwarz uses the measure of a measurable set containing the original
support, rather than the total ambient volume. -/
theorem integral_abs_sq_le_support_volume {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) {S : Set α}
    (hS : MeasurableSet S) (hfinite : μ S ≠ ∞) (hsupp : Function.support f ⊆ S) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ μ.real S * ∫ x, f x ^ 2 ∂μ := by
  let v := hf.norm.toLp (fun x => ‖f x‖)
  let w := indicatorConstLp 2 hS hfinite (1 : ℝ)
  have hv : (v : α → ℝ) =ᵐ[μ] fun x => ‖f x‖ := hf.norm.coeFn_toLp
  have hpair : ⟪w, v⟫_ℝ = ∫ x, |f x| ∂μ := by
    rw [L2.inner_indicatorConstLp_one]
    calc
      _ = ∫ x in S, |f x| ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hv] with x hx
        simpa only [Real.norm_eq_abs] using hx
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        have hz : f x = 0 := by
          by_contra hn
          exact hx (hsupp hn)
        simp [hz])
  have hself : ⟪v, v⟫_ℝ = ∫ x, f x ^ 2 ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx, Real.inner_apply, ← pow_two, Real.norm_eq_abs, sq_abs]
  have hindicator : ⟪w, w⟫_ℝ = μ.real S := by
    simpa only [Set.inter_self] using
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hS hS hfinite hfinite
  have h := real_inner_mul_inner_self_le w v
  simpa only [hpair, hself, hindicator, pow_two] using h
end RicciFlow.Analysis.Sobolev
