/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.DensityGibbs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Indicator tests for density entropy

A measurable indicator potential has an explicit exponential normalizer. Its Gibbs
bound controls the reference mass of an event carrying positive density mass. The
reference mass is proved positive before taking its logarithmic reciprocal.
-/

set_option autoImplicit false

namespace MeasureTheory

/-- The indicator potential with height `log (1 / μ.real A)` has actual normalizer
`2 - μ.real A` under a probability reference measure. -/
theorem integral_exp_log_inv_measure_indicator
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) (hpos : 0 < μ.real A) :
    (∫ x, Real.exp (A.indicator (fun _ => Real.log (1 / μ.real A)) x) ∂μ) =
      2 - μ.real A := by
  classical
  have hexp : (fun x => Real.exp
      (A.indicator (fun _ => Real.log (1 / μ.real A)) x)) =
      (fun x => 1 + A.indicator (fun _ => 1 / μ.real A - 1) x) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Real.exp_log (one_div_pos.mpr hpos)]
      ring
    · simp [hx]
  rw [hexp, integral_add (integrable_const _)
    ((integrable_const _).indicator hA), integral_const,
    integral_indicator_const _ hA, probReal_univ, smul_eq_mul, one_mul]
  change 1 + μ.real A * (1 / μ.real A - 1) = 2 - μ.real A
  rw [mul_sub, mul_one_div_cancel hpos.ne', mul_one]
  ring

/-- A positive actual density mass implies a positive reference mass and the exact
Gibbs lower bound for the logarithmic indicator potential. The density need only be
nonnegative almost everywhere. -/
theorem integral_mul_log_ge_indicator_gibbs
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {A : Set α}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1)
    (hA : MeasurableSet A) (hpos : 0 < ∫ x in A, f x ∂μ) :
    0 < μ.real A ∧
      (∫ x in A, f x ∂μ) * Real.log (1 / μ.real A) -
          Real.log (2 - μ.real A) ≤
        ∫ x, f x * Real.log (f x) ∂μ := by
  classical
  have hb : 0 < μ.real A := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro hz
    have hm : μ A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp hz.symm
    have hr : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hm
    simp only [hr, integral_zero_measure] at hpos
    exact hpos.false
  have hb1 : μ.real A ≤ 1 := measureReal_le_one
  let V : α → ℝ := A.indicator (fun _ => Real.log (1 / μ.real A))
  have hexp : (fun x => Real.exp (V x)) =
      (fun x => 1 + A.indicator (fun _ => 1 / μ.real A - 1) x) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [V, Set.indicator_of_mem hx, Real.exp_log (one_div_pos.mpr hb)]
      ring
    · simp [V, hx]
  have hV : Integrable (fun x => Real.exp (V x)) μ := by
    rw [hexp]
    exact (integrable_const _).add ((integrable_const _).indicator hA)
  have hpair : (fun x => f x * V x) =
      (fun x => A.indicator f x * Real.log (1 / μ.real A)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [V, hx]
  have hfV : Integrable (fun x => f x * V x) μ := by
    rw [hpair]
    exact (hf.indicator hA).mul_const _
  have hZ : (∫ x, Real.exp (V x) ∂μ) = 2 - μ.real A :=
    integral_exp_log_inv_measure_indicator hA hb
  have hZpos : 0 < ∫ x, Real.exp (V x) ∂μ := by
    rw [hZ]
    linarith
  have hg := integral_mul_log_ge_gibbs hf0 hf hHf hfV hfm hV hZpos
  rw [hpair, integral_mul_const, integral_indicator hA, hZ] at hg
  exact ⟨hb, hg⟩

/-- An event carrying at least half the density mass gives the reference-mass
entropy lower bound with the universal `log 2` loss. -/
theorem integral_mul_log_ge_half_log_inv_measure
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {A : Set α}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1)
    (hA : MeasurableSet A) (hmass : (1 / 2 : ℝ) ≤ ∫ x in A, f x ∂μ) :
    0 < μ.real A ∧
      (1 / 2 : ℝ) * Real.log (1 / μ.real A) - Real.log 2 ≤
        ∫ x, f x * Real.log (f x) ∂μ := by
  have hpos : 0 < ∫ x in A, f x ∂μ := lt_of_lt_of_le (by norm_num) hmass
  obtain ⟨hb, hg⟩ := integral_mul_log_ge_indicator_gibbs hf0 hf hHf hfm hA hpos
  have hb1 : μ.real A ≤ 1 := measureReal_le_one
  have hlog : 0 ≤ Real.log (1 / μ.real A) :=
    Real.log_nonneg ((le_div_iff₀ hb).2 (by simpa only [one_mul] using hb1))
  have hmass' := mul_le_mul_of_nonneg_right hmass hlog
  have hnorm : Real.log (2 - μ.real A) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨hb, by linarith⟩

end MeasureTheory
