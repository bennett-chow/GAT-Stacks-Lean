/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A circle meets a line in a null set of directions

Let `c` and `c'` be two distinct centres in the plane, and let `d = c' − c`. The point
`c + s (cos θ, sin θ)` is equidistant from `c` and `c'` exactly when
`|s u(θ) − d|² = s²`, that is, when `d₁ cos θ + d₂ sin θ = |d|² / (2 s)`.
For `d ≠ 0`, the directions `θ` that solve such an equation form a Lebesgue-null set.

This is the tie condition `μ {θ | ρ i θ = s} = 0` needed by
`RicciFlow.Geometry.Surface.radialArea_hasDerivAt` for disks in the Euclidean plane. The exit
radius of a ray from centre `i` equals `s` only in directions where the point at distance `s`
lies on the bisector with some other centre `j`. There are finitely many `j`, so these
directions form a finite union of null sets.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory

/-- **A circle meets a line in a null set of directions.** If `(a, b) ≠ (0, 0)`, the set of
angles with `a cos θ + b sin θ = c` is Lebesgue-null. -/
theorem volume_trig_level_eq_zero (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {θ : ℝ | a * Real.cos θ + b * Real.sin θ = c} = 0 := by
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 : z.re = 0 := by rw [h0]; rfl
    have h2 : z.im = 0 := by rw [h0]; rfl
    rcases h with h | h
    · exact h h1
    · exact h h2
  set R : ℝ := ‖z‖
  set φ : ℝ := Complex.arg z
  have hR : 0 < R := norm_pos_iff.mpr hz0
  have ha : R * Real.cos φ = a := Complex.norm_mul_cos_arg z
  have hb : R * Real.sin φ = b := Complex.norm_mul_sin_arg z
  have hsub : {θ : ℝ | a * Real.cos θ + b * Real.sin θ = c} ⊆
      (fun x => x + φ) '' {x : ℝ | Real.cos x = c / R} := by
    intro θ hθ
    refine ⟨θ - φ, ?_, by simp⟩
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    rw [Real.cos_sub, eq_div_iff hR.ne', ← hθ, ← ha, ← hb]
    ring
  refine measure_mono_null hsub ?_
  refine Set.Countable.measure_zero (Set.Countable.image ?_ _) _
  rcases Set.eq_empty_or_nonempty {x : ℝ | Real.cos x = c / R} with he | ⟨x0, hx0⟩
  · rw [he]; exact Set.countable_empty
  · have : {x : ℝ | Real.cos x = c / R} ⊆
        ⋃ k : ℤ, {2 * k * Real.pi + x0, 2 * k * Real.pi - x0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx hx0
      obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp (hx0.trans hx.symm)
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨k, hk⟩
    exact (Set.countable_iUnion fun k => (Set.toFinite _).countable).mono this

end RicciFlow.Geometry.Surface
