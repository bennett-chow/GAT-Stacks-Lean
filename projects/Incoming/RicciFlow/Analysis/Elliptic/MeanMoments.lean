/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviMean

/-! # A bound for the loss of a mean inequality from two moments -/

open Set MeasureTheory

namespace Real.LeviMean

variable {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Y → E} {d : LeviMean Y}
  {B C : ℝ}

/-- In these coordinates the barycenter is the center and the second
moment about it is bounded by a constant times the test scale. -/
def HasMoments (d : LeviMean Y) (z : Y → E) (B : ℝ) : Prop :=
  (∫ y, z y ∂d.μ) = z d.center ∧
    (∫ y, ‖z y - z d.center‖ ^ 2 ∂d.μ) ≤ B * d.scale

variable [T2Space Y] [OpensMeasurableSpace Y] [CompleteSpace E]

/-- The first-order term in the estimate at the center averages to zero. -/
theorem HasMoments.linear (h : d.HasMoments z B) (cz : ContinuousOn z d.carrier)
    (A : E →L[ℝ] ℝ) :
    (∫ y, A (z y - z d.center) ∂d.μ) = 0 := by
  let _ := d.prob
  have hi : Integrable z d.μ := by
    have h' := cz.integrableOn_compact (μ := d.μ) d.compact
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem d.supported] at h'
  have sub : Integrable (fun y => z y - z d.center) d.μ :=
    hi.sub (integrable_const (z d.center))
  rw [A.integral_comp_comm sub, integral_sub hi (integrable_const _), h.1]
  simp

/-- A quadratic supporting inequality bounds the possible decrease of
a centered mean by C times the second moment. -/
theorem HasMoments.cost (h : d.HasMoments z B) (cz : ContinuousOn z d.carrier)
    {f : E → ℝ} (cf : Continuous f) (hc : 0 ≤ C)
    (lower : ∀ x : E, ∃ A : E →L[ℝ] ℝ, ∀ y, f x + A (y - x) - C * ‖y - x‖ ^ 2 ≤ f y) :
    f (z d.center) - (∫ y, f (z y) ∂d.μ) ≤ C * B * d.scale := by
  let _ := d.prob
  obtain ⟨A, ha⟩ := lower (z d.center)
  have diff : ContinuousOn (fun y => z y - z d.center) d.carrier := cz.sub continuousOn_const
  have ia : Integrable (fun y => A (z y - z d.center)) d.μ :=
    d.integrable (A.continuous.comp_continuousOn diff)
  have iq : Integrable (fun y => ‖z y - z d.center‖ ^ 2) d.μ :=
    d.integrable (diff.norm.pow 2)
  have i₁ : Integrable (fun y => f (z d.center) + A (z y - z d.center)) d.μ :=
    (integrable_const _).add ia
  have ig : Integrable (fun y => f (z y)) d.μ := d.integrable (cf.comp_continuousOn cz)
  have i₂ : Integrable (fun y => f (z y) + C * ‖z y - z d.center‖ ^ 2) d.μ :=
    ig.add (iq.const_mul C)
  have est := integral_mono i₁ i₂ fun y => sub_le_iff_le_add.mp (ha (z y))
  rw [integral_add (integrable_const _) ia,
    integral_add ig (iq.const_mul C),
    h.linear cz A, integral_const_mul] at est
  simp only [integral_const, probReal_univ, one_smul, add_zero] at est
  rw [mul_assoc]
  linarith [mul_le_mul_of_nonneg_left h.2 hc]

end Real.LeviMean
