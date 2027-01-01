/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.L2DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! Strong L2 convergence under uniformly bounded, pointwise convergent multipliers. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Bounded scalar multipliers converging almost everywhere act continuously
on a strongly converging real L2 sequence. All output classes are tied to the
actual pointwise products. -/
theorem Lp.tendsto_bounded_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → X → ℝ} {b : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hab : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C)
    (halim : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    {v : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 g))
    (w : ℕ → Lp ℝ 2 μ) (z : Lp ℝ 2 μ)
    (hw : ∀ n, w n =ᵐ[μ] fun x => a n x * v n x)
    (hz : z =ᵐ[μ] fun x => b x * g x) : Tendsto w atTop (𝓝 z) := by
  have haL (n : ℕ) : MemLp (a n) ⊤ μ := memLp_top_of_bound (ha n) C
    (by simpa only [Real.norm_eq_abs] using hab n)
  have htmem (n : ℕ) : MemLp (fun x => a n x * g x) 2 μ := (haL n).fun_mul (Lp.memLp g)
  let t (n : ℕ) : Lp ℝ 2 μ := (htmem n).toLp _
  have ht : Tendsto t atTop (𝓝 z) := by
    apply Lp.tendsto_of_dominated_convergence ((Lp.memLp g).norm.const_mul C)
    · intro n
      filter_upwards [(htmem n).coeFn_toLp, hab n] with x hx hax
      rw [hx, norm_mul, Real.norm_eq_abs (a n x)]
      exact mul_le_mul_of_nonneg_right hax (norm_nonneg _)
    · filter_upwards [ae_all_iff.mpr (fun n => (htmem n).coeFn_toLp), halim, hz]
        with x hx hax hzx
      have he : (fun n => t n x) = fun n => a n x * g x := funext hx
      rw [he, hzx]
      exact hax.mul_const _
  have hdist (n : ℕ) : dist (w n) (t n) ≤ C * dist (v n) g := by
    rw [dist_eq_norm, dist_eq_norm]
    have hn : ‖w n - t n‖ ≤ ‖C • (v n - g)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (w n) (t n), hw n, (htmem n).coeFn_toLp,
        Lp.coeFn_smul C (v n - g), Lp.coeFn_sub (v n) g, hab n]
        with x h1 h2 h3 h4 h5 h6
      change t n x = a n x * g x at h3
      simp only [h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply, smul_eq_mul, h5,
        ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC,
      neg_add_eq_sub, norm_sub_rev] using hn
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hvd := tendsto_iff_dist_tendsto_zero.mp hv
  have htd := tendsto_iff_dist_tendsto_zero.mp ht
  have hupper : Tendsto (fun n => C * dist (v n) g + dist (t n) z) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hvd.const_mul C).add htd
  apply squeeze_zero (fun _ => dist_nonneg) _ hupper
  intro n
  exact (dist_triangle (w n) (t n) z).trans (add_le_add (hdist n) le_rfl)
end MeasureTheory
