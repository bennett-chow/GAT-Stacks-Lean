/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeMetricChord

/-! # A compact quadratic test for directional trace -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Transfer a pair of opposite translations to a truncated
quadratic. The cutoff edge contributes with favorable sign. -/
def nativeQuadraticCutoffContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (ρ : Measure E) [Measure.IsAddHaarMeasure ρ]
    (y d : E) (R : ℝ) (D : E → ℝ), 0 < R → Integrable D ρ → (∀ᵐ x ∂ρ, 0 ≤ D x) →
    let K := fun x => max 0 (R ^ 2 - ‖x - y‖ ^ 2)
    let I := fun w : E => ∫ x in Metric.ball y R, K x * (D x - D (x + w)) ∂ρ
    I d + I (-d) ≤ 2 * ‖d‖ ^ 2 * ∫ x, D x ∂ρ

private theorem cutoff_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (y d x : E) (R : ℝ) :
    let K := fun z => max 0 (R ^ 2 - ‖z - y‖ ^ 2)
    (K x - K (x - d)) + (K x - K (x - -d)) ≤ 2 * ‖d‖ ^ 2 := by
  intro K
  by_cases h : R ^ 2 - ‖x - y‖ ^ 2 ≤ 0
  · have hx : K x = 0 := max_eq_left h
    rw [hx]
    linarith only [show 0 ≤ K (x - d) from le_max_left _ _,
      show 0 ≤ K (x - -d) from le_max_left _ _, sq_nonneg ‖d‖]
  have hm : R ^ 2 - ‖x - y - d‖ ^ 2 ≤ K (x - d) := by
    rw [sub_right_comm x y d]
    exact le_max_right _ _
  have hp : R ^ 2 - ‖x - y + d‖ ^ 2 ≤ K (x - -d) := by
    rw [← sub_neg_eq_add, sub_right_comm x y (-d)]
    exact le_max_right _ _
  have hx : K x = R ^ 2 - ‖x - y‖ ^ 2 := max_eq_right (not_le.mp h).le
  rw [hx]
  linarith only [hm, hp, parallelogram_law_with_norm ℂ (x - y) d]

/-- Move the translations off the given integrable function.
The cutoff has a corner at the boundary and needs no derivative. -/
theorem native_quadratic_cutoff : nativeQuadraticCutoffContract := by
  intro E _ _ _ _ _ ρ _ y d R D hR hi hn K I
  have hc : Continuous K := by unfold K; fun_prop
  have hb (x : E) : ‖K x‖ ≤ R ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ K x from le_max_left _ _)]
    exact max_le (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  have hk := hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hb)
  have hs (w : E) : Integrable (fun x => K (x - w) * D x) ρ :=
    hi.bdd_mul (hc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => hb (x - w))
  have he (w : E) : I w = ∫ x, K x * D x - K (x - w) * D x ∂ρ := by
    have hj : Integrable (fun x => K x * D (x + w)) ρ :=
      ((measurePreserving_add_right ρ w).integrable_comp_of_integrable hi).bdd_mul
        hc.aestronglyMeasurable (ae_of_all _ hb)
    have ht : (∫ x, K (x - w) * D x ∂ρ) = ∫ x, K x * D (x + w) ∂ρ := by
      rw [← integral_add_right_eq_self (fun x => K (x - w) * D x) w]
      simp
    unfold I
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub hk (hs w), ht,
      ← integral_sub hk hj]
    · simp only [mul_sub]
    · intro x hx
      have hx' : R ≤ ‖x - y‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hz : K x = 0 := max_eq_left (sub_nonpos.mpr (pow_le_pow_left₀ hR.le hx' _))
      rw [hz, zero_mul]
  have hi' (w : E) : Integrable (fun x => K x * D x - K (x - w) * D x) ρ := hk.sub (hs w)
  rw [he, he, ← integral_add (hi' d) (hi' (-d)), ← integral_const_mul]
  refine integral_mono_ae ((hi' d).add (hi' (-d))) (hi.const_mul _) ?_
  filter_upwards [hn] with x hx
  have h := mul_le_mul_of_nonneg_right (cutoff_pair y d x R) hx
  simpa only [add_mul, sub_mul] using h

end DifferentialGeometry.PDE.RicciFlow
end
