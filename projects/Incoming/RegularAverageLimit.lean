/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted passage of the spatial submean to the proper solution.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Passing a corrected average to a limit on the regular open

Fix the center and its probability measure first. The additive constant
in the smooth approximants cancels from the submean. The correction q
stays fixed, so only the centered approximants need a common bound.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace MMPCheck

/-- The approximants may converge only on the regular open S, where the
integrals and the value at the center are both taken. -/
theorem regular_average_limit {S : Type*} [MeasurableSpace S]
    {σ : Measure S} [IsProbabilityMeasure σ] {u : ℝ → S → ℝ} {f q : S → ℝ}
    {d C : ℝ} (x : S) (hf : Integrable f σ) (hq : Integrable q σ)
    (hu : ∀ a ∈ Ioc (0 : ℝ) 1, Measurable (u a))
    (bound : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ y, |u a y - d| ≤ C)
    (lim : ∀ y, Tendsto (fun a => u a y - d) (𝓝[>] 0) (𝓝 (f y)))
    (mean : ∀ a ∈ Ioc (0 : ℝ) 1, u a x + q x ≤ ∫ y, u a y + q y ∂σ) :
    f x + q x ≤ ∫ y, f y + q y ∂σ := by
  have early : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have hi : Tendsto (fun a => ∫ y, u a y - d ∂σ) (𝓝[>] 0) (𝓝 (∫ y, f y ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun a y => u a y - d)
      (fun _ => C) ?_ ?_ (integrable_const _) (ae_of_all _ lim)
    · filter_upwards [early] with a ha
      exact ((hu a ha).sub measurable_const).aestronglyMeasurable
    · filter_upwards [early] with a ha
      exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using bound a ha y
  rw [integral_add hf hq]
  apply le_of_tendsto_of_tendsto ((lim x).add_const (q x)) (hi.add_const (∫ y, q y ∂σ))
  filter_upwards [early] with a ha
  have iu : Integrable (u a) σ := by
    refine Integrable.of_bound (hu a ha).aestronglyMeasurable (C + |d|) (ae_of_all _ ?_)
    intro y
    rw [Real.norm_eq_abs]
    calc
      |u a y| = |(u a y - d) + d| := by rw [sub_add_cancel]
      _ ≤ |u a y - d| + |d| := abs_add_le _ _
      _ ≤ C + |d| := add_le_add (bound a ha y) le_rfl
  have h := mean a ha
  rw [integral_add iu hq] at h
  rw [integral_sub iu (integrable_const d), integral_const, probReal_univ, one_smul]
  linarith only [h]

end MMPCheck
