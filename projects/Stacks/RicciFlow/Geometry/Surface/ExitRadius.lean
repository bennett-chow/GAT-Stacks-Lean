/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Surface.CircleTies
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The exit radius of a ray from a nearest-centre cell in the plane

Put one centre at the origin and let `d = c' − c` be the offset of another centre. The ray
`r ↦ r (cos θ, sin θ)` crosses the perpendicular bisector of `0` and `d` at
`r = |d|² / (2 p)`, where `p = d₁ cos θ + d₂ sin θ`, provided `p > 0`. Otherwise it never crosses
it. Following the endpoint remark on the request, rays that never exit are cut off at a fixed
radius `R` (taken larger than the radii of interest), and the crossing radius is capped at `R`
as well. The exit radius from the cell is the minimum of these capped crossing radii over the
other centres.

We prove that each capped crossing radius is measurable and nonnegative. For `0 < s ≠ R`, its
level set `{θ | exitTime d R θ = s}` is null, by the circle–line lemma
`volume_trig_level_eq_zero`. The minimum over finitely many centres attains one of them, so
the exit radius has the same properties. These are the hypotheses on `ρ` in
`radialArea_hasDerivAt`, for the angular Lebesgue measure on any bounded set of directions.
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory

/-- The radius at which the ray in direction `θ` from the origin meets the bisector of `0` and
`d`, capped at `R` (and equal to `R` if the ray never meets it). -/
noncomputable def exitTime (d : ℝ × ℝ) (R θ : ℝ) : ℝ :=
  if 0 < d.1 * Real.cos θ + d.2 * Real.sin θ then
    min R ((d.1 ^ 2 + d.2 ^ 2) / (2 * (d.1 * Real.cos θ + d.2 * Real.sin θ)))
  else R

/-- The capped exit radius from the nearest-centre cell, over the offsets `d j` of the other
centres. -/
noncomputable def exitRadius {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ × ℝ) (R θ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j => exitTime (d j) R θ

/-- **Measurability and sign of the exit radius.** -/
theorem exitRadius_measurable_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ × ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    Measurable (exitRadius d R) ∧ ∀ θ, 0 ≤ exitRadius d R θ := by
  have hE : ∀ j, Measurable (exitTime (d j) R) := fun j => by
    have hp : Continuous fun θ : ℝ => (d j).1 * Real.cos θ + (d j).2 * Real.sin θ := by
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hp.measurable)
      (measurable_const.min (measurable_const.div (measurable_const.mul hp.measurable)))
      measurable_const
  refine ⟨?_, fun θ => ?_⟩
  · have hfun : exitRadius d R =
        Finset.univ.inf' Finset.univ_nonempty fun j => exitTime (d j) R := by
      funext θ
      simp [exitRadius, Finset.inf'_apply]
    rw [hfun]
    exact Finset.inf'_induction Finset.univ_nonempty _ (fun _f hf _g hg => hf.inf hg)
      fun j _ => hE j
  · refine Finset.le_inf' _ _ fun j _ => ?_
    unfold exitTime
    split_ifs with h
    · exact le_min hR (by positivity)
    · exact hR

/-- **Ties are null.** For distinct centres (`d j ≠ 0`) and `0 < s ≠ R`, the directions in which
the exit radius equals `s` form a Lebesgue-null set. -/
theorem volume_exitRadius_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ × ℝ)
    (hd : ∀ j, d j ≠ 0) (R : ℝ) {s : ℝ} (hs : 0 < s) (hsR : s ≠ R) :
    volume {θ : ℝ | exitRadius d R θ = s} = 0 := by
  have hsub : {θ : ℝ | exitRadius d R θ = s} ⊆ ⋃ j, {θ : ℝ |
      (d j).1 * Real.cos θ + (d j).2 * Real.sin θ = ((d j).1 ^ 2 + (d j).2 ^ 2) / (2 * s)} := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq] at hθ
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
      fun j => exitTime (d j) R θ
    rw [exitRadius, hj] at hθ
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq]
    unfold exitTime at hθ
    split_ifs at hθ with hp
    · rcases min_choice R (((d j).1 ^ 2 + (d j).2 ^ 2) /
          (2 * ((d j).1 * Real.cos θ + (d j).2 * Real.sin θ))) with h | h
      · exact absurd (h ▸ hθ).symm hsR
      · rw [h] at hθ
        rw [eq_div_iff (by positivity), ← hθ]
        have hne : (d j).1 ^ 2 + (d j).2 ^ 2 ≠ 0 := by
          intro h0
          apply hd j
          have h1 : (d j).1 = 0 := by nlinarith [sq_nonneg (d j).1, sq_nonneg (d j).2]
          have h2 : (d j).2 = 0 := by nlinarith [sq_nonneg (d j).1, sq_nonneg (d j).2]
          exact Prod.ext h1 h2
        field_simp
    · exact absurd hθ.symm hsR
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  apply volume_trig_level_eq_zero
  by_contra h
  push Not at h
  exact hd j (Prod.ext h.1 h.2)

end RicciFlow.Geometry.Surface
