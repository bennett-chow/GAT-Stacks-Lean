/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.SecondMoment
import Mathlib.Analysis.Real.Sqrt

/-!
# Endpoint distance from averaged lengths and actions

A finite measure on complete trajectories need not have mass one. These lemmas
retain its positive real mass in both the endpoint cost and the action term.

The endpoint theorem is abstract: callers supply endpoint maps, an L2 length
bound, and an integrable action. It does not construct curves or assert that a
Kahler--Ricci flow supplies these data.
-/

noncomputable section

open MeasureTheory

namespace MeasureTheory

/-- Cauchy--Schwarz against constants, retaining the actual positive finite mass. -/
theorem integral_sq_le_mass_mul_integral_sq_of_pos {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) (hm : 0 < μ.real Set.univ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  have hv := integral_norm_sq_eq_variance_add_integral_sq hf
  simp only [Real.norm_eq_abs, sq_abs] at hv
  have hn : 0 ≤ ∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have hi : (μ.real Set.univ)⁻¹ * (∫ x, f x ∂μ) ^ 2 ≤
      ∫ x, f x ^ 2 ∂μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hi hm.le
  simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm), one_mul] using hmul

/-- An averaged length bound from an almost-everywhere quadratic action bound. -/
theorem integral_div_mass_le_sqrt_of_sq_le {X : Type*}
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f a : X → ℝ} {L : ℝ}
    (hf : MemLp f 2 μ) (ha : Integrable a μ)
    (hm : 0 < μ.real Set.univ)
    (hfa : ∀ᵐ x ∂μ, f x ^ 2 ≤ L * a x) :
    (∫ x, f x ∂μ) / μ.real Set.univ ≤
      Real.sqrt (L * (∫ x, a x ∂μ) / μ.real Set.univ) := by
  apply Real.le_sqrt_of_sq_le
  have hs := integral_sq_le_mass_mul_integral_sq_of_pos hf hm
  have hi := integral_mono_ae hf.integrable_sq (ha.const_mul L) hfa
  rw [integral_const_mul] at hi
  have hbound := hs.trans (mul_le_mul_of_nonneg_left hi hm.le)
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hm) hm]
  nlinarith [mul_le_mul_of_nonneg_right hbound hm.le]

end MeasureTheory

namespace Metric

/-- Average the endpoint triangle inequality and use Cauchy--Schwarz for the
length bound. The measure may be any finite measure of positive mass. -/
theorem dist_le_endpoint_cost_add_sqrt_action {C Y : Type*}
    [MeasurableSpace C] [PseudoMetricSpace Y]
    {μ : Measure C} [IsFiniteMeasure μ]
    {p q : Y} {start finish : C → Y} {len action : C → ℝ} {L : ℝ}
    (hm : 0 < μ.real Set.univ)
    (hs : Integrable (fun c => dist p (start c)) μ)
    (ht : Integrable (fun c => dist (finish c) q) μ)
    (hl : MemLp len 2 μ) (ha : Integrable action μ)
    (hend : ∀ᵐ c ∂μ, dist (start c) (finish c) ≤ len c)
    (henergy : ∀ᵐ c ∂μ, len c ^ 2 ≤ L * action c) :
    dist p q ≤
      ((∫ c, dist p (start c) ∂μ) + (∫ c, dist (finish c) q ∂μ)) /
        μ.real Set.univ +
      Real.sqrt (L * (∫ c, action c ∂μ) / μ.real Set.univ) := by
  have hli : Integrable len μ := hl.integrable (by norm_num)
  have htri : ∀ᵐ c ∂μ, dist p q ≤ dist p (start c) + len c +
      dist (finish c) q := by
    filter_upwards [hend] with c hc
    have h1 := dist_triangle p (start c) q
    have h2 := dist_triangle (start c) (finish c) q
    linarith
  have hsum : Integrable (fun c => dist p (start c) + len c) μ := hs.add hli
  have hi := integral_mono_ae (integrable_const (dist p q))
    ((hs.add hli).add ht) htri
  simp only [Pi.add_apply] at hi
  rw [integral_const, smul_eq_mul, integral_add hsum ht,
    integral_add hs hli] at hi
  have hquot : dist p q ≤
      ((∫ c, dist p (start c) ∂μ) + (∫ c, dist (finish c) q ∂μ)) /
        μ.real Set.univ + (∫ c, len c ∂μ) / μ.real Set.univ := by
    rw [← add_div, le_div_iff₀ hm]
    linarith
  exact hquot.trans (add_le_add le_rfl
    (integral_div_mass_le_sqrt_of_sq_le hl ha hm henergy))

end Metric

