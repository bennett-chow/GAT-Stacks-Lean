/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equal-distance shells near the endpoint of a ray -/

namespace RicciFlow.Geometrization.PointedRayShell

open Set Metric
open scoped NNReal

/-- A map to the nonnegative ray sending the mark to zero has small equal-radius
shells if its additive error on distances is small. -/
theorem shell_diameter_le {X : Type*} [PseudoMetricSpace X] (f : X → ℝ≥0) (o : X)
    (h0 : f o = 0) {δ : ℝ} (h : ∀ p q, |dist (f p) (f q) - dist p q| ≤ δ)
    {x y : X} (hr : dist o x = dist o y) : dist x y ≤ 3 * δ := by
  have radial (z : X) : |(f z : ℝ) - dist o z| ≤ δ := by
    simpa only [h0, NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg (f z).coe_nonneg] using h o z
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (radial x)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (radial y)
  have hxy : |(f x : ℝ) - f y| ≤ 2 * δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdist := (abs_le.mp (h x y)).1
  rw [NNReal.dist_eq] at hdist
  linarith

/-- A ball of radius ten in a flat quotient contains, on the same shell about its
mark, two points separated by any distance from the mark attained in that ball.
Their construction uses a nearly shortest lift and its two opposite halves. -/
theorem opposite_halves (Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (o : EuclideanSpace ℝ (Fin 2) ⧸ Λ) (q : Metric.closedBall o 10) :
    ∃ x y : Metric.closedBall o 10,
      dist o (x : EuclideanSpace ℝ (Fin 2) ⧸ Λ) = dist o y ∧
      dist x y = dist o (q : EuclideanSpace ℝ (Fin 2) ⧸ Λ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨v, hv, hnear⟩ := QuotientAddGroup.exists_norm_mk_lt
    ((q : E ⧸ Λ) - o) (show 0 < (1 : ℝ) by norm_num)
  let half := (1 / 2 : ℝ) • v
  let h : E ⧸ Λ := (QuotientAddGroup.mk' Λ) half
  have hh : h + h = (q : E ⧸ Λ) - o := by
    calc h + h = (QuotientAddGroup.mk' Λ) (half + half) := (map_add _ _ _).symm
         _ = (QuotientAddGroup.mk' Λ) v := by
           congr 1
           dsimp [half]
           rw [← add_smul]
           norm_num
         _ = (q : E ⧸ Λ) - o := hv
  have hq : ‖(q : E ⧸ Λ) - o‖ ≤ 10 := by
    simpa only [mem_closedBall, dist_eq_norm] using q.property
  have hbound : ‖h‖ ≤ 10 := by
    have hproj : ‖h‖ ≤ ‖half‖ := QuotientAddGroup.norm_mk_le_norm
    have hhNorm : ‖half‖ = (1 / 2 : ℝ) * ‖v‖ := by
      simp [half, norm_smul]
    linarith
  have hleft : dist (o - h) o = ‖h‖ := by
    rw [dist_eq_norm, show o - h - o = -h by abel, norm_neg]
  have hright : dist (o + h) o = ‖h‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  let x : closedBall o 10 := ⟨o - h, hleft.le.trans hbound⟩
  let y : closedBall o 10 := ⟨o + h, hright.le.trans hbound⟩
  refine ⟨x, y, ?_, ?_⟩
  · change dist o (o - h) = dist o (o + h)
    rw [dist_comm o, dist_comm o (o + h), hleft, hright]
  · change dist (o - h) (o + h) = dist o (q : E ⧸ Λ)
    rw [dist_comm (o - h), dist_eq_norm, show (o + h) - (o - h) = h + h by abel, hh,
      ← dist_eq_norm, dist_comm]

/-- On a Euclidean plane modulo a full lattice this is the actual flat torus distance.
If the pointed radius-ten ball admits a ray approximation with additive error δ,
every point in the ball lies within 3δ of the mark. -/
theorem flat_quotient_tip_distortion (Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (o : EuclideanSpace ℝ (Fin 2) ⧸ Λ)
    (f : Metric.closedBall o 10 → ℝ≥0)
    (h0 : f ⟨o, mem_closedBall_self (by norm_num)⟩ = 0)
    {δ : ℝ} (h : ∀ p q, |dist (f p) (f q) - dist p q| ≤ δ) (q : Metric.closedBall o 10) :
    dist o (q : EuclideanSpace ℝ (Fin 2) ⧸ Λ) ≤ 3 * δ := by
  obtain ⟨x, y, hr, hxy⟩ := opposite_halves Λ o q
  let mark : Metric.closedBall o 10 := ⟨o, mem_closedBall_self (by norm_num)⟩
  exact hxy ▸ shell_diameter_le f mark h0 h (show dist mark x = dist mark y from hr)

/-- If the same map covers the far endpoint 10 up to δ, its distance error and
coverage error cannot both be less than two. -/
theorem flat_quotient_cannot_cover_interval (Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (o : EuclideanSpace ℝ (Fin 2) ⧸ Λ)
    (f : Metric.closedBall o 10 → ℝ≥0)
    (h0 : f ⟨o, mem_closedBall_self (by norm_num)⟩ = 0)
    {δ : ℝ} (h : ∀ p q, |dist (f p) (f q) - dist p q| ≤ δ)
    (hend : ∃ q, dist (f q) (10 : ℝ≥0) ≤ δ) : 2 ≤ δ := by
  obtain ⟨q, hq⟩ := hend
  let mark : Metric.closedBall o 10 := ⟨o, mem_closedBall_self (by norm_num)⟩
  have hrad := (abs_le.mp (h mark q)).2
  have hval : f mark = 0 := h0
  rw [hval, NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg,
    abs_of_nonneg (f q).coe_nonneg] at hrad
  change (f q : ℝ) - dist o (q : EuclideanSpace ℝ (Fin 2) ⧸ Λ) ≤ δ at hrad
  have hfar : |(f q : ℝ) - 10| ≤ δ := hq
  linarith [(abs_le.mp hfar).1, flat_quotient_tip_distortion Λ o f h0 h q]

end RicciFlow.Geometrization.PointedRayShell

#print axioms RicciFlow.Geometrization.PointedRayShell.shell_diameter_le
#print axioms RicciFlow.Geometrization.PointedRayShell.opposite_halves
#print axioms RicciFlow.Geometrization.PointedRayShell.flat_quotient_tip_distortion
#print axioms RicciFlow.Geometrization.PointedRayShell.flat_quotient_cannot_cover_interval
