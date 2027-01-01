/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Almost-everywhere differentiability from local absolute continuity -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology

/-- If every point of a set has a surrounding interval of absolute continuity,
then the function is differentiable almost everywhere on that set. -/
theorem ae_differentiableAt_of_locally_absolutelyContinuous
    {f : ℝ → ℝ} {U : Set ℝ}
    (hlocal : ∀ x ∈ U, ∃ a b, a < x ∧ x < b ∧ AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x, x ∈ U → DifferentiableAt ℝ f x := by
  classical
  apply ae_iff.mpr
  apply measure_null_of_locally_null
  intro x hx
  have hxU : x ∈ U := by by_contra hn; exact hx (fun h => (hn h).elim)
  obtain ⟨a, b, hax, hxb, hac⟩ := hlocal x hxU
  refine ⟨{y | ¬(y ∈ U → DifferentiableAt ℝ f y)} ∩ Ioo a b,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hax hxb)), ?_⟩
  apply measure_mono_null _ (ae_iff.mp hac.ae_differentiableAt)
  intro y hy hd
  have hyab : y ∈ uIcc a b := by
    rw [uIcc_of_le (hax.trans hxb).le]
    exact ⟨hy.2.1.le, hy.2.2.le⟩
  exact hy.1 (fun _ => hd hyab)
