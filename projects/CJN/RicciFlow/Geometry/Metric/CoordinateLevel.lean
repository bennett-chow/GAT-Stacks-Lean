/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
/-! Exact coordinate-level hits for a continuous approximate Euclidean
translation, with controlled hitting time and full-vector displacement. -/

noncomputable section
open Set WithLp
namespace RicciFlow.Geometry
/-- A continuous approximate coordinate translation hits every buffered
coordinate level. The same actual point has controlled hitting time and
full-vector displacement, not just the selected scalar coordinate. -/
theorem exists_coordinate_level_of_uniform_translation
    {k : ℕ} (j : Fin k) {v : ℝ → EuclideanSpace ℝ (Fin k)} {v₀ : EuclideanSpace ℝ (Fin k)}
    {T ε c : ℝ} (hT : 0 ≤ T)
    (hc : |c - v₀ j| ≤ T - ε)
    (hcont : ContinuousOn (fun t => v t j) (Icc (-T) T))
    (herror : ∀ t ∈ Icc (-T) T, ‖v t - v₀ - t • PiLp.single 2 j 1‖ ≤ ε) :
    ∃ t ∈ Icc (-T) T, v t j = c ∧ |t - (c - v₀ j)| ≤ ε ∧
      ‖v t - v₀ - (c - v₀ j) • PiLp.single 2 j 1‖ ≤ 2 * ε := by
  have hab : -T ≤ T := by linarith
  have hscalar (t : ℝ) (ht : t ∈ Icc (-T) T) : |v t j - v₀ j - t| ≤ ε := by
    have hh := PiLp.norm_apply_le (v t - v₀ - t • PiLp.single 2 j 1) j
    have hh' : |v t j - v₀ j - t| ≤ ‖v t - v₀ - t • PiLp.single 2 j 1‖ := by
      simpa [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, Real.norm_eq_abs] using hh
    exact hh'.trans (herror t ht)
  have hleft := abs_le.mp (hscalar (-T) (left_mem_Icc.mpr hab))
  have hright := abs_le.mp (hscalar T (right_mem_Icc.mpr hab))
  have hc' := abs_le.mp hc
  have hlevel : c ∈ Icc (v (-T) j) (v T j) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab hcont hlevel
  change v t j = c at heq
  have htime : |t - (c - v₀ j)| ≤ ε := by
    have hh := hscalar t ht
    rw [heq] at hh
    have he : t - (c - v₀ j) = -(c - v₀ j - t) := by ring
    rwa [he, abs_neg]
  refine ⟨t, ht, heq, htime, ?_⟩
  have he : v t - v₀ - (c - v₀ j) • PiLp.single 2 j 1 =
      (v t - v₀ - t • PiLp.single 2 j 1) +
        (t - (c - v₀ j)) • PiLp.single 2 j 1 := by module
  rw [he]
  apply (norm_add_le _ _).trans
  have hnorm : ‖(t - (c - v₀ j)) • (PiLp.single 2 j 1 : EuclideanSpace ℝ (Fin k))‖ ≤ ε := by
    simpa only [norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using htime
  linarith [herror t ht]
end RicciFlow.Geometry
