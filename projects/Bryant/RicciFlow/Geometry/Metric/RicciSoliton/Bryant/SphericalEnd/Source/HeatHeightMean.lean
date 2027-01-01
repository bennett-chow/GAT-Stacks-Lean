/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyQuadraticBarrier

/-! # Exact mean from a uniform family of quadratic estimates -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- An envelope of squared moment bounds about every real center determines
the mean exactly, since the quadratic terms in the center cancel. -/
theorem integrable_and_integral_eq_of_square_shift_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hm : AEStronglyMeasurable f μ) {m C : ℝ}
    (hh : ∀ F : ℝ, Integrable (fun x => (f x-F)^2) μ ∧
        (∫ x, (f x-F)^2 ∂μ) ≤ (m-F)^2 + C) :
    Integrable f μ ∧ ∫ x, f x ∂μ = m := by
  have hs : Integrable (fun x => (f x)^2) μ := by simpa only [sub_zero] using (hh 0).1
  have hi : Integrable f μ := (hs.add (integrable_const (1:ℝ))).mono' hm (Eventually.of_forall
    fun x => by
      change |f x| ≤ (f x)^2 + 1
      rcases le_or_gt 0 (f x) with h | h
      · rw [abs_of_nonneg h]
        nlinarith [sq_nonneg (f x-1)]
      · rw [abs_of_neg h]
        nlinarith [sq_nonneg (f x+1)])
  refine ⟨hi,?_⟩
  let v := ∫ x, (f x)^2 ∂μ
  let a := ∫ x, f x ∂μ
  have hb (F : ℝ) : 2*(m-a)*F ≤ m^2+C-v := by
    have he := (hh F).2
    have hexp (x : X) : (f x-F)^2 = (f x)^2 - (2*F)*f x + F^2 := by ring
    simp only [hexp] at he
    have hmul : Integrable (fun x => (2*F)*f x) μ := hi.const_mul _
    have hsub : Integrable (fun x => (f x)^2 - (2*F)*f x) μ := hs.sub hmul
    rw [integral_add hsub (integrable_const (F^2)),integral_sub hs hmul,integral_const_mul,
      integral_const,probReal_univ,smul_eq_mul,one_mul] at he
    dsimp only [v,a]
    linarith only [he]
  change a = m
  by_contra hn
  have hne : 2*(m-a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hn))
  have h := hb ((m^2+C-v+1)/(2*(m-a)))
  rw [mul_div_cancel₀ _ hne] at h
  linarith

/-- The exact mean and the centered variance bound for a drifting quadratic
supersolution. The physical potential may be unbounded above or below. -/
theorem mean_variance_of_drifting_square_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hm : AEStronglyMeasurable f μ) (y drift C : ℝ)
    (hh : ∀ F : ℝ, Integrable (fun x => (f x-F)^2) μ ∧
        (∫ x, (f x-F)^2 ∂μ) ≤ (y-F+drift)^2 + C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = y+drift ∧
      Integrable (fun x => (f x-(y+drift))^2) μ ∧ (∫ x, (f x-(y+drift))^2 ∂μ) ≤ C := by
  have hcenter (F : ℝ) : y-F+drift = y+drift-F := by ring
  simp_rw [hcenter] at hh
  obtain ⟨hi,he⟩ := integrable_and_integral_eq_of_square_shift_bound μ f hm hh
  have h := hh (y+drift)
  simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
    And.intro hi (And.intro he h)

end BryantBlueprint.SphericalEnd
