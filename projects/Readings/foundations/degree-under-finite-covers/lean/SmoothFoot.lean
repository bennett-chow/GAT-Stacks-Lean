/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The vertical circles at the infinite foot

In the reciprocal chart, zero represents the infinite foot. The vertical
coordinate at a quarter turn has a corner. A smooth surjection of the chart
which is constant near zero removes this defect, keeping every parametrized
loop. These statements concern the coordinate formulas, with real angle.
-/

noncomputable section

namespace RicciFlow.Poincare.SmoothFoot

open Real Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The horizontal, vertical and last coordinates in the reciprocal chart. -/
def point (q : E) (θ : ℝ) : E × ℝ × ℝ :=
  (((1 - cos θ) / (1 + ‖q‖ ^ 2)) • q,
    -sin θ * ‖q‖ / √(1 + ‖q‖ ^ 2),
    1 - (1 - cos θ) * ‖q‖ ^ 2 / (1 + ‖q‖ ^ 2))

/-- Collapse the unit ball and keep every point of radius at least two. -/
def flatFoot (q : E) : E :=
  smoothTransition ((‖q‖ ^ 2 - 1) / 3) • q

-- BEGIN READER quarter_turn_corner
theorem quarter_turn_corner [Nontrivial E] :
    ¬ DifferentiableAt ℝ (fun q : E => (point q (π / 2)).2.1) 0 := by
  intro h
  have hs : DifferentiableAt ℝ (fun q : E => √(1 + ‖q‖ ^ 2)) 0 := by
    exact (differentiableAt_const _ |>.add (differentiableAt_id.norm_sq ℝ)).sqrt (by simp)
  have eq : (fun q : E => -(point q (π / 2)).2.1 * √(1 + ‖q‖ ^ 2)) = (‖·‖) := by
    funext q
    have hne : √(1 + ‖q‖ ^ 2) ≠ 0 := by positivity
    simp [point, div_mul_cancel₀ _ hne]
  exact not_differentiableAt_norm_zero E (eq ▸ h.neg.mul hs)
-- END READER quarter_turn_corner

-- BEGIN READER flatFoot_regions
theorem flatFoot_regions (q : E) :
    (‖q‖ ≤ 1 → flatFoot q = 0) ∧ (2 ≤ ‖q‖ → flatFoot q = q) := by
  unfold flatFoot
  constructor
  · intro h
    have ht : (‖q‖ ^ 2 - 1) / 3 ≤ 0 := by nlinarith [norm_nonneg q]
    rw [smoothTransition.zero_of_nonpos ht, zero_smul]
  · intro h
    have ht : 1 ≤ (‖q‖ ^ 2 - 1) / 3 := by nlinarith
    rw [smoothTransition.one_of_one_le ht, one_smul]
-- END READER flatFoot_regions

-- BEGIN READER flatFoot_smooth
theorem flatFoot_smooth :
    ContDiff ℝ ∞ (flatFoot : E → E) ∧ ContDiff ℝ ∞ (fun q : E => ‖flatFoot q‖) := by
  have hc : ContDiff ℝ ∞ (fun q : E => smoothTransition ((‖q‖ ^ 2 - 1) / 3)) :=
    smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 3)
  refine ⟨hc.smul contDiff_id, contDiff_iff_contDiffAt.mpr ?_⟩
  intro q
  by_cases h : q = 0
  · subst q
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hsmall : ∀ᶠ x : E in 𝓝 0, ‖x‖ < 1 :=
      (continuous_norm.tendsto (0 : E)).eventually (gt_mem_nhds (by simp))
    filter_upwards [hsmall] with x hx
    rw [(flatFoot_regions x).1 (le_of_lt hx), norm_zero]
  · apply (hc.contDiffAt.mul (contDiffAt_norm ℝ h)).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by
      change ‖flatFoot x‖ = smoothTransition ((‖x‖ ^ 2 - 1) / 3) * ‖x‖
      rw [flatFoot, norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg _)]
-- END READER flatFoot_smooth

-- BEGIN READER flatFoot_surjective
theorem flatFoot_surjective : Function.Surjective (flatFoot : E → E) := by
  intro y
  by_cases h : y = 0
  · exact ⟨y, by rw [h, (flatFoot_regions _).1 (by simp)]⟩
  have hy := norm_pos_iff.mpr h
  let T := max 1 (2 / ‖y‖)
  have hT : 1 ≤ T := le_max_left _ _
  have ht : 0 ≤ T := zero_le_one.trans hT
  have hlarge : 2 ≤ ‖T • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact (div_le_iff₀ hy).mp (le_max_right _ _)
  let f (t : ℝ) := smoothTransition ((‖t • y‖ ^ 2 - 1) / 3) * t
  have hf : Continuous f := by unfold f; fun_prop
  have htop : f T = T := by
    unfold f
    rw [smoothTransition.one_of_one_le (by nlinarith), one_mul]
  have h1 : (1 : ℝ) ∈ Set.Icc (f 0) (f T) := ⟨by simp [f], htop.symm ▸ hT⟩
  obtain ⟨t, _, he⟩ := intermediate_value_Icc ht hf.continuousOn h1
  refine ⟨t • y, ?_⟩
  rw [flatFoot, smul_smul]
  change f t • y = y
  rw [he, one_smul]
-- END READER flatFoot_surjective

-- BEGIN READER smooth_evaluation
theorem smooth_evaluation :
    ContDiff ℝ ∞ (fun p : E × ℝ => point (flatFoot p.1) p.2) := by
  have hq : ContDiff ℝ ∞ (fun p : E × ℝ => flatFoot p.1) :=
    flatFoot_smooth.1.comp contDiff_fst
  have hr : ContDiff ℝ ∞ (fun p : E × ℝ => ‖flatFoot p.1‖) :=
    flatFoot_smooth.2.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun p : E × ℝ => 1 + ‖flatFoot p.1‖ ^ 2) :=
    contDiff_const.add (hr.pow 2)
  have hp (p : E × ℝ) : 0 < 1 + ‖flatFoot p.1‖ ^ 2 := by positivity
  have hc : ContDiff ℝ ∞ (fun p : E × ℝ => 1 - cos p.2) :=
    contDiff_const.sub contDiff_snd.cos
  exact ((hc.div hd fun p => (hp p).ne').smul hq).prodMk
    (((contDiff_snd.sin.neg.mul hr).div (hd.sqrt fun p => (hp p).ne')
      fun p => (sqrt_pos.mpr (hp p)).ne').prodMk
    (contDiff_const.sub ((hc.mul (hr.pow 2)).div hd fun p => (hp p).ne')))
-- END READER smooth_evaluation

end RicciFlow.Poincare.SmoothFoot
