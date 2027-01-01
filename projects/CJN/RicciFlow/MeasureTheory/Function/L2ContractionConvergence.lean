/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.BoundedL2Multiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pointwise normal contractions converge strongly on L2

A family of scalar 1-Lipschitz maps fixing zero and converging pointwise to
the identity converges strongly on every actual L2 class. Dominated convergence
uses four times the squared input representative, with no finite volume bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace LipschitzWith
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem tendsto_compLp_of_pointwise_id
    (ψ : ℕ → ℝ → ℝ) (hψ : ∀ n, LipschitzWith 1 (ψ n)) (h0 : ∀ n, ψ n 0 = 0)
    (hlim : ∀ t : ℝ, Tendsto (fun n => ψ n t) atTop (𝓝 t)) (u : Lp ℝ 2 μ) :
    Tendsto (fun n => (hψ n).compLp (h0 n) u) atTop (𝓝 u) := by
  let F : ℕ → X → ℝ := fun n x => (ψ n (u x) - u x)^2
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((hψ n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
      (Lp.aestronglyMeasurable u)).pow 2
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ 4 * u x^2 := by
    apply Eventually.of_forall
    intro x
    have hp : |ψ n (u x)| ≤ |u x| := by
      simpa only [h0 n, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] using
        (hψ n).dist_le_mul (u x) 0
    have hd : |ψ n (u x) - u x| ≤ 2 * |u x| :=
      (abs_sub _ _).trans ((add_le_add hp le_rfl).trans_eq (by ring))
    have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (ψ n (u x) - u x), sq_abs (u x)]
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro x
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hlim (u x)).sub_const (u x)).pow 2
  have hInt : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => 4 * u x^2) hF ((Lp.memLp u).integrable_sq.const_mul 4) hbound hpoint
  have he (n : ℕ) : ‖(hψ n).compLp (h0 n) u - u‖^2 = ∫ x, F n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hψ n).compLp (h0 n) u) u,
      (hψ n).coeFn_compLp (h0 n) u] with x hx hy
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [Pi.sub_apply, hy, Function.comp_def, F]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, ← he, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hInt

end LipschitzWith
