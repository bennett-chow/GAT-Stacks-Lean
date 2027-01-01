/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Bounded weights on a common support

A coefficient only needs to be bounded where the nonnegative densities are
supported. No global bound on the coefficient or finite ambient measure is
assumed. Integrability and vanishing of the weighted integrals are conclusions.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Integration.Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable signed weight bounded on the common support preserves vanishing
integrals of integrable nonnegative densities. -/
theorem integral_weight_mul_tendsto_zero_of_common_support
    {f : ℕ → X → ℝ} {w : X → ℝ} {K : Set X} {C : ℝ}
    (hw : AEStronglyMeasurable w μ) (hwC : ∀ x ∈ K, ‖w x‖ ≤ C)
    (hi : ∀ j, Integrable (f j) μ) (h0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x)
    (hs : ∀ j, ∀ᵐ x ∂μ, x ∉ K → f j x = 0)
    (hl : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => w x * f j x) μ) ∧
      Tendsto (fun j => ∫ x, w x * f j x ∂μ) atTop (𝓝 0) := by
  have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖w x * f j x‖ ≤ max C 0 * f j x := by
    filter_upwards [h0 j, hs j] with x hx hz
    by_cases hxK : x ∈ K
    · rw [norm_mul, Real.norm_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right ((hwC x hxK).trans (le_max_left _ _)) hx
    · simp only [hz hxK, mul_zero, norm_zero, le_refl]
  have hwfi (j : ℕ) : Integrable (fun x => w x * f j x) μ :=
    ((hi j).const_mul (max C 0)).mono' (hw.mul (hi j).aestronglyMeasurable) (hb j)
  refine ⟨hwfi, ?_⟩
  have hbound (j : ℕ) : ‖∫ x, w x * f j x ∂μ‖ ≤ max C 0 * (∫ x, f j x ∂μ) := by
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hwfi j).norm ((hi j).const_mul _) (hb j)).trans_eq
        (integral_const_mul _ _))
  apply squeeze_zero_norm hbound
  simpa only [mul_zero] using hl.const_mul (max C 0)

/-- Uniformly vanishing scalar errors have vanishing weighted square integrals.
Individual bounds suffice for initial terms; no common bound is assumed. -/
theorem integral_weight_mul_sq_tendsto_zero_of_uniform
    {f : ℕ → X → ℝ} {w : X → ℝ}
    (hw : Integrable w μ) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hb : ∀ j, ∃ B : ℝ, ∀ᵐ x ∂μ, ‖f j x‖ ≤ B)
    (hl : TendstoUniformly f (fun _ => 0) atTop) :
    (∀ j, Integrable (fun x => w x * (f j x) ^ 2) μ) ∧
      Tendsto (fun j => ∫ x, w x * (f j x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hmeas (j : ℕ) : AEStronglyMeasurable (fun x => (f j x) ^ 2) μ := (hf j).pow 2
  have hi (j : ℕ) : Integrable (fun x => w x * (f j x) ^ 2) μ := by
    obtain ⟨B, hB⟩ := hb j
    apply hw.mul_bdd (hmeas j) (c := (max B 0) ^ 2)
    filter_upwards [hB] with x hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_max_left _ _)) 2
  refine ⟨hi, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hl) 1 zero_lt_one)
  apply (tendsto_add_atTop_iff_nat N).1
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (fun x => ‖w x‖)
    (fun j => (hi (j + N)).aestronglyMeasurable) hw.norm
    (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · simpa only [integral_zero] using h
  · have hj : ‖f (j + N) x‖ ≤ 1 := by
      simpa only [dist_zero_left] using (hN (j + N) (Nat.le_add_left N j) x).le
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hj 2)
      (norm_nonneg _)).trans_eq (by simp)
  · simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (((hl.tendsto_at x).comp (tendsto_add_atTop_nat N)).pow 2).const_mul (w x)

omit [MeasurableSpace X] in
/-- A multiplier bounded on a common support preserves uniform convergence of
that same sequence, even when it is unbounded elsewhere. -/
theorem tendstoUniformly_mul_of_common_support
    {v : ℕ → X → ℝ} {u w : X → ℝ} {K : Set X} {C : ℝ}
    (hw : ∀ x ∈ K, ‖w x‖ ≤ C)
    (hv : ∀ j x, x ∉ K → v j x = 0) (hu : ∀ x, x ∉ K → u x = 0)
    (hl : TendstoUniformly v u atTop) :
    TendstoUniformly (fun j x => w x * v j x) (fun x => w x * u x) atTop := by
  rw [Metric.tendstoUniformly_iff] at hl ⊢
  intro ε hε
  have hD : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hl (ε / max C 1) (div_pos hε hD)] with j hj x
  by_cases hx : x ∈ K
  · calc
      dist (w x * u x) (w x * v j x) = ‖w x‖ * dist (u x) (v j x) := by
        simp only [Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs]
      _ ≤ max C 1 * dist (u x) (v j x) :=
        mul_le_mul_of_nonneg_right ((hw x hx).trans (le_max_left _ _)) (dist_nonneg)
      _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left (hj x) hD
      _ = ε := mul_div_cancel₀ ε hD.ne'
  · simpa only [hu x hx, hv j x hx, mul_zero, dist_self] using hε

end RicciFlow.Analysis.Integration.Integral
