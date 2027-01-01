/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Comparing measurements along surface Ricci flow

The geometric hypotheses, including the area and curvature transport equations
and the comparison of small balls, are established separately in the book.
-/

open MeasureTheory
namespace RicciFlow.SurfaceFigures

/-- At the fixed equator the transported east length equals the conformal
factor on lengths. The perpendicular rectangle has area one. -/
theorem equatorial_stretch {east north : ℝ} (hgrow : 1 < east)
    (harea : east * north = 1) :
    north = 1 / east ∧ north < 1 ∧ east * east > 1 := by
  have he : 0 < east := by linarith
  have hn : north = 1 / east := (eq_div_iff he.ne').2 (by rwa [mul_comm])
  refine ⟨hn, ?_, ?_⟩
  · rw [hn, div_lt_iff₀ he, one_mul]
    exact hgrow
  · nlinarith

/-- A divergence-free change is orthogonal to the gradient in the area
inner product. Given that orthogonality, the energy minimum is strict. -/
theorem least_kinetic_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E) (h : inner ℝ X Y = 0) :
    ‖X + Y‖ ^ 2 / 2 = ‖X‖ ^ 2 / 2 + ‖Y‖ ^ 2 / 2 ∧
    (‖X + Y‖ ^ 2 / 2 ≤ ‖X‖ ^ 2 / 2 ↔ Y = 0) := by
  have hp := norm_add_sq_real X Y
  rw [h, mul_zero, add_zero] at hp
  refine ⟨by rw [hp, add_div], ?_⟩
  constructor
  · intro he
    by_contra hy
    have := sq_pos_of_pos (norm_pos_iff.mpr hy)
    linarith
  · rintro rfl
    simp

/-- Use the area latitude at a fixed instant as a spatial coordinate. The
transport equations give rates w − X and R(w − V) for the two band shares. -/
theorem between_observers {R X V w : ℝ} (hR : 0 < R) :
    (w - X < 0 ∧ 0 < R * (w - V)) ↔ V < w ∧ w < X := by
  have step : 0 < R * (w - V) ↔ 0 < w - V := by
    simpa using (mul_lt_mul_iff_right₀ hR (b := 0) (c := w - V))
  rw [sub_neg, step, sub_pos, and_comm]

/-- The companion and the current metric assign different areas to
the same infinitesimal region. One mass can have two densities. -/
theorem companion_densities {mass area scale : ℝ} (hm : 0 < mass) (ha : 0 < area) :
    Real.log (mass / (Real.exp (-scale) * area)) =
      Real.log (mass / area) + scale := by
  rw [Real.log_div hm.ne' (by positivity), Real.log_mul (by positivity) ha.ne',
      Real.log_exp, Real.log_div hm.ne' ha.ne']
  ring

/-- If a nonnegative peak can fall by at most L times distance, a disk
whose radius satisfies L r ≤ ε/2 forces a lower bound for the integral.
The local area bound is an input. The application is to u = |P|. -/
theorem peak_integral {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (u : S → ℝ) (hu : Integrable (fun x => u x ^ 2) μ) (p : S)
    {ε L r c : ℝ} (he : 0 < ε) (hL : 0 ≤ L) (hr : 0 < r) (hc : 0 < c)
    (hs : L * r ≤ ε / 2) (hp : ε ≤ u p)
    (hfall : ∀ x ∈ Metric.ball p r, u p - u x ≤ L * dist x p)
    (harea : c * r ^ 2 ≤ μ.real (Metric.ball p r)) :
    0 < c * r ^ 2 * (ε / 2) ^ 2 ∧
    c * r ^ 2 * (ε / 2) ^ 2 ≤ ∫ x, u x ^ 2 ∂μ := by
  refine ⟨by positivity, ?_⟩
  have hhalf (x : S) (hx : x ∈ Metric.ball p r) : (ε / 2) ^ 2 ≤ u x ^ 2 := by
    have hd := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le hL
    have hb := hfall x hx
    have hlow : ε / 2 ≤ u x := by linarith
    exact pow_le_pow_left₀ (by positivity) hlow 2
  calc
    _ ≤ μ.real (Metric.ball p r) * (ε / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right harea (sq_nonneg _)
    _ = ∫ _x in Metric.ball p r, (ε / 2) ^ 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Metric.ball p r, u x ^ 2 ∂μ :=
      setIntegral_mono_on (integrableOn_const) hu.integrableOn measurableSet_ball hhalf
    _ ≤ ∫ x, u x ^ 2 ∂μ :=
      setIntegral_le_integral hu (Filter.Eventually.of_forall fun x => sq_nonneg (u x))

end RicciFlow.SurfaceFigures
