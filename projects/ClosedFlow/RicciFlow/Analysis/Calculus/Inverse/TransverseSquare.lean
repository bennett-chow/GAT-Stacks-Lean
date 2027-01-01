/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic

/-! # Nonempty transverse fibers from approximate identity maps

A transverse disk of radius three whose differential is within one quarter of
the identity and whose center maps within one quarter of zero covers the
entire square `[-1,1]²`. This is a quantitative nonemptiness step; regularity
of the selected values still comes from Sard, independently.
-/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal
namespace RicciFlow.Analysis

/-- Uniform derivative control on a convex disk gives the actual nonlinear
approximation required by the quantitative inverse theorem. -/
theorem approximates_id_on_closedBall_of_fderiv_sub_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → V} {b : V} {r : ℝ} {c : ℝ≥0}
    (hf : ∀ x ∈ closedBall b r, DifferentiableAt ℝ f x)
    (hdf : ∀ x ∈ closedBall b r, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ V‖ ≤ c) :
    ApproximatesLinearOn f (ContinuousLinearMap.id ℝ V) (closedBall b r) c := by
  apply LipschitzOnWith.approximatesLinearOn
  apply (convex_closedBall b r : Convex ℝ (closedBall b r)).lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℝ)
  · intro x hx
    exact (hf x hx).sub (ContinuousLinearMap.id ℝ V).differentiableAt
  · intro x hx
    rw [fderiv_sub (hf x hx) (ContinuousLinearMap.id ℝ V).differentiableAt,
      ContinuousLinearMap.fderiv]
    exact_mod_cast hdf x hx

/-- A quarter-approximate identity on the radius-three disk covers the radius-two disk. -/
theorem surjOn_closedBall_two_of_quarter_approx_id
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NontrivialTopology V] {f : V → V}
    (hf : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ V)
      (closedBall 0 3) (1 / 4)) (hcenter : ‖f 0‖ ≤ 1 / 4) :
    SurjOn f (closedBall 0 3) (closedBall 0 2) := by
  let e := ContinuousLinearEquiv.refl ℝ V
  have hnorm : (e.toNonlinearRightInverse.nnnorm : ℝ) = 1 := by
    change (‖ContinuousLinearMap.id ℝ V‖₊ : ℝ) = 1
    rw [ContinuousLinearMap.nnnorm_id]
    rfl
  have ho := hf.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
    (by norm_num : (0 : ℝ) ≤ 3) (Subset.refl _)
  intro a ha
  apply ho
  rw [mem_closedBall, hnorm]
  have ha' : ‖a‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using ha
  have hd : dist a (f 0) ≤ ‖a‖ + ‖f 0‖ := by
    simpa only [dist_eq_norm] using norm_sub_le a (f 0)
  norm_num only [inv_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at ⊢
  linarith

/-- The actual transverse coordinate map covers every point of the square;
the witness is an actual point in the original radius-three parameter disk. -/
theorem surjOn_square_of_quarter_approx_id
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (closedBall 0 3) (1 / 4)) (hcenter : ‖f 0‖ ≤ 1 / 4) :
    ∀ a : EuclideanSpace ℝ (Fin 2), (∀ k, |a k| ≤ 1) →
      ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3, f z = a := by
  intro a ha
  apply surjOn_closedBall_two_of_quarter_approx_id hf hcenter
  rw [EuclideanSpace.closedBall_zero_eq 2 (by norm_num)]
  simp only [mem_ofPred_eq, Fin.sum_univ_two]
  have h0 : a 0 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (ha 0)
  have h1 : a 1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (ha 1)
  nlinarith

end RicciFlow.Analysis
