/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Actual parabolic depth and its comparison cylinders -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E : Type*} [NormedAddCommGroup E]

/-- Distance to the spatial boundary and square-root distance to the bottom time. -/
def parabolicDepth (x₀ : E) (R a t : ℝ) (x : E) : ℝ :=
  min (R - dist x x₀) (Real.sqrt (t - a))

/-- The actual depth is continuous, including the bottom-time endpoint. -/
theorem continuous_parabolicDepth (x₀ : E) (R a : ℝ) :
    Continuous (fun p : ℝ × E => parabolicDepth x₀ R a p.1 p.2) :=
  (continuous_const.sub (continuous_snd.dist continuous_const)).min
    ((continuous_fst.sub continuous_const).sqrt)

/-- The depth is nonnegative and at most the radius on the closed spatial ball. -/
theorem parabolicDepth_bounds (x₀ : E) (R a t : ℝ) {x : E}
    (hx : x ∈ closedBall x₀ R) :
    0 ≤ parabolicDepth x₀ R a t x ∧ parabolicDepth x₀ R a t x ≤ R := by
  have hd := mem_closedBall.mp hx
  refine ⟨le_min (sub_nonneg.mpr hd) (Real.sqrt_nonneg _), ?_⟩
  exact (min_le_left _ _).trans (sub_le_self _ dist_nonneg)

/-- The actual depth vanishes on the bottom and spatial sphere. -/
theorem parabolicDepth_boundary (x₀ : E) (R a : ℝ) :
    (∀ x ∈ closedBall x₀ R, parabolicDepth x₀ R a a x = 0) ∧
    (∀ t, ∀ x ∈ sphere x₀ R, parabolicDepth x₀ R a t x = 0) := by
  constructor
  · intro x hx
    simp only [parabolicDepth, sub_self, Real.sqrt_zero]
    exact min_eq_right (sub_nonneg.mpr (mem_closedBall.mp hx))
  · intro t x hx
    simp only [parabolicDepth, mem_sphere.mp hx, sub_self]
    exact min_eq_left (Real.sqrt_nonneg _)

/-- The radius-depth/4 cylinder about a positive-depth point lies strictly
inside the original spatial ball and above the bottom time, and retains at
least half its central depth throughout its closure. -/
theorem parabolicDepth_comparison_cylinder
    {x₀ x y : E} {R a b t s : ℝ}
    (ht : t ∈ Icc a b)
    (hd : 0 < parabolicDepth x₀ R a t x)
    (hs : s ∈ Icc (t - (parabolicDepth x₀ R a t x / 4) ^ 2) t)
    (hy : y ∈ closedBall x (parabolicDepth x₀ R a t x / 4)) :
    s ∈ Ioc a b ∧ y ∈ ball x₀ R ∧
      parabolicDepth x₀ R a t x / 2 ≤ parabolicDepth x₀ R a s y := by
  let d := parabolicDepth x₀ R a t x
  have hdx : d ≤ R - dist x x₀ := min_le_left _ _
  have hdt : d ≤ Real.sqrt (t - a) := min_le_right _ _
  have hsqrt := Real.sq_sqrt (sub_nonneg.mpr ht.1)
  have hd2 : d ^ 2 ≤ t - a := by
    have := (sq_le_sq₀ hd.le (Real.sqrt_nonneg _)).2 hdt
    nlinarith
  have hsy : dist y x₀ ≤ d / 4 + dist x x₀ :=
    (dist_triangle y x x₀).trans (add_le_add (mem_closedBall.mp hy) le_rfl)
  have hsa : a < s := by nlinarith [hs.1, sq_pos_of_pos hd]
  refine ⟨⟨hsa, hs.2.trans ht.2⟩, ?_, ?_⟩
  · apply mem_ball.mpr
    linarith
  · apply le_min
    · linarith
    · have hsqrt' := Real.sq_sqrt (sub_nonneg.mpr hsa.le)
      have hsn := Real.sqrt_nonneg (s - a)
      nlinarith [hs.1]

end RicciFlow.Analysis.Parabolic.LocalCylinder
