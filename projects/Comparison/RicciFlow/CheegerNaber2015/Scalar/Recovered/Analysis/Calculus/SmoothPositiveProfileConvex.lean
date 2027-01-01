/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothPositiveProfile
import Mathlib.Analysis.Convex.Deriv

/-! Convexity and actual derivative bounds for the canonical smooth positive part. -/
noncomputable section
open Set
open scoped ContDiff
namespace Real

/-- The smooth positive profile is monotone with derivative in the unit interval. -/
theorem smoothPositiveProfile_deriv_mem_Icc (ε t : ℝ) :
    deriv (smoothPositiveProfile ε) t ∈ Icc (0 : ℝ) 1 := by
  have hm : Monotone (smoothPositiveProfile ε) := by
    intro x y hxy
    exact smoothMax.monotone_left ε 0 (sub_le_sub_right hxy ε)
  have hn := norm_deriv_le_of_lipschitz (smoothPositiveProfile_lipschitz ε) (x₀ := t)
  refine ⟨hm.deriv_nonneg, ?_⟩
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, NNReal.coe_one] using hn)

/-- The smooth positive profile is convex for positive smoothing scale. -/
theorem smoothPositiveProfile_convex {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (smoothPositiveProfile ε) := by
  exact smoothMax.comp_convexOn hε
    ((convexOn_id convex_univ).sub (concaveOn_const ε convex_univ))
    (convexOn_const 0 convex_univ)

/-- The actual second derivative of the smooth positive profile is nonnegative. -/
theorem smoothPositiveProfile_deriv2_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (deriv (smoothPositiveProfile ε)) t := by
  have hm : Monotone (deriv (smoothPositiveProfile ε)) := by
    intro x y hxy
    exact (smoothPositiveProfile_convex hε).monotoneOn_deriv
      (fun z _ => (smoothPositiveProfile_contDiff ε).differentiable (by simp) z)
      (mem_univ x) (mem_univ y) hxy
  exact hm.deriv_nonneg
/-- Adding a real constant to the smooth positive profile costs at most
twice the original square plus twice the constant square. -/
theorem smoothPositiveProfile_add_sq_le {ε δ : ℝ} (hε : 0 < ε)
    (t : ℝ) : (δ + smoothPositiveProfile ε t) ^ 2 ≤ 2 * t ^ 2 + 2 * δ ^ 2 := by
  obtain ⟨hp0, hp⟩ := smoothPositiveProfile_bounds hε t
  have hh : smoothPositiveProfile ε t ≤ |t| :=
    hp.trans (max_le (le_abs_self t) (abs_nonneg t))
  have hs := (sq_le_sq₀ hp0 (abs_nonneg t)).mpr hh
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (δ - smoothPositiveProfile ε t)]
end Real
