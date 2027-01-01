/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.BoundedL2Multiplier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual bounded measurable multiplication on scalar L2

The Holder bilinear map makes an L-infinity class act on the actual L2 space.
Uniformly bounded coefficients converging almost everywhere act strongly on
a fixed L2 vector; the same holds for strongly convergent L2 vectors.
Dominated convergence uses the squared fixed representative, with no finite
total measure assumption.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def mulL2 (a : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 a

theorem coeFn_mulL2 (a : Lp ℝ ∞ μ) (u : Lp ℝ 2 μ) :
    mulL2 a u =ᵐ[μ] fun x => a x * u x := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) a u] with x hx
  exact hx.trans (by simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul])

theorem norm_mulL2_apply_le_of_ae_bound (a : Lp ℝ ∞ μ) {C : ℝ≥0}
    (hC : ∀ᵐ x ∂μ, |a x| ≤ C) (u : Lp ℝ 2 μ) : ‖mulL2 a u‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulL2 a u, hC] with x hx hax
  rw [hx, norm_mul, Real.norm_eq_abs (a x)]
  exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)

theorem tendsto_mulL2_fixed_of_ae_tendsto
    (a : ℕ → Lp ℝ ∞ μ) (b : Lp ℝ ∞ μ) {C : ℝ≥0}
    (hC : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C)
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x))) (u : Lp ℝ 2 μ) :
    Tendsto (fun n => mulL2 (a n) u) atTop (𝓝 (mulL2 b u)) := by
  have hbC : ∀ᵐ x ∂μ, |b x| ≤ C := by
    filter_upwards [countable_iInter_mem.mpr hC, hb] with x hx hy
    exact le_of_tendsto (hy.abs) (Eventually.of_forall fun n => (mem_iInter.mp hx n))
  let F : ℕ → X → ℝ := fun n x => (a n x * u x - b x * u x)^2
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((Lp.aestronglyMeasurable (a n)).mul (Lp.aestronglyMeasurable u)).sub
      ((Lp.aestronglyMeasurable b).mul (Lp.aestronglyMeasurable u))).pow 2
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 * (C : ℝ))^2 * u x^2 := by
    filter_upwards [hC n, hbC] with x hx hy
    have hd : |a n x - b x| ≤ 2 * (C : ℝ) :=
      (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sub_mul, mul_pow]
    have hsquare : (a n x - b x)^2 ≤ (2 * (C : ℝ))^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hb] with x hx
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hx.mul_const (u x)).sub_const (b x * u x)).pow 2
  have hInt : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => (2 * (C : ℝ))^2 * u x^2) hFm
      ((Lp.memLp u).integrable_sq.const_mul _) hdom hpoint
  have he (n : ℕ) : ‖mulL2 (a n) u - mulL2 b u‖^2 = ∫ x, F n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mulL2 (a n) u) (mulL2 b u),
      coeFn_mulL2 (a n) u, coeFn_mulL2 b u] with x hx hy hz
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [Pi.sub_apply, hy, hz, F]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, ← he, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hInt

theorem tendsto_mulL2_of_ae_tendsto
    (a : ℕ → Lp ℝ ∞ μ) (b : Lp ℝ ∞ μ) {C : ℝ≥0}
    (hC : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C)
    (hb : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => mulL2 (a n) (u n)) atTop (𝓝 (mulL2 b v)) := by
  have hfixed := tendsto_mulL2_fixed_of_ae_tendsto a b hC hb v
  have hbound (n : ℕ) : ‖mulL2 (a n) (u n) - mulL2 b v‖ ≤
      C * ‖u n - v‖ + ‖mulL2 (a n) v - mulL2 b v‖ := by
    calc
      _ ≤ ‖mulL2 (a n) (u n) - mulL2 (a n) v‖ + ‖mulL2 (a n) v - mulL2 b v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [← map_sub]
        exact add_le_add (norm_mulL2_apply_le_of_ae_bound (a n) (hC n) _) le_rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) hbound
  simpa only [mul_zero, zero_add] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (C : ℝ)).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hfixed)

end MeasureTheory.Lp
