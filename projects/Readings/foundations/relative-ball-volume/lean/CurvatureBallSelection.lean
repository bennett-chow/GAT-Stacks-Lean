/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Selecting a metric ball on which curvature varies by at most a factor of four

The supporting radial lemmas and their metric-ball specialization are included
here to run the proof directly against Mathlib.
-/

/-
# Radial point selection by an approximate supremum

A bounded height function has a point at which its height controls all earlier
points within a prescribed increase of a radial function. The proof keeps the
radial budget as an invariant and uses one approximate supremum, without an
iterative selection sequence. No metric or Ricci-flow assumptions are needed.
-/

open Set

namespace RicciFlow.Analysis

/-- Select a point with doubled-height control and a retained radial budget.
The base height is positive; heights elsewhere may have either sign.
The nonnegative parameter `A` also permits the zero-width case. -/
theorem exists_radial_doubling_point
    {X T : Type*} [Preorder T] (S : Set X)
    (height radial : X → ℝ) (time : X → T)
    (hbounded : BddAbove (height '' S))
    {x₀ : X} (hx₀ : x₀ ∈ S) (hx₀_pos : 0 < height x₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ x ∈ S, time x ≤ time x₀ ∧ height x₀ ≤ height x ∧
      radial x + 2 * A / height x ≤ radial x₀ + 2 * A / height x₀ ∧
      ∀ y ∈ S, time y ≤ time x →
        radial y ≤ radial x + A / height x → height y ≤ 2 * height x := by
  classical
  let F : Set X := {x ∈ S | time x ≤ time x₀ ∧ height x₀ ≤ height x ∧
    radial x + 2 * A / height x ≤ radial x₀ + 2 * A / height x₀}
  have hF₀ : x₀ ∈ F := ⟨hx₀, le_rfl, le_rfl, le_rfl⟩
  have hFsub : F ⊆ S := fun x hx => hx.1
  have hFbounded : BddAbove (height '' F) := hbounded.mono (image_mono hFsub)
  have hFnonempty : (height '' F).Nonempty := ⟨height x₀, mem_image_of_mem height hF₀⟩
  have hsup : 0 < sSup (height '' F) :=
    hx₀_pos.trans_le (le_csSup hFbounded (mem_image_of_mem height hF₀))
  obtain ⟨v, hv, hvlarge⟩ := exists_lt_of_lt_csSup hFnonempty (half_lt_self hsup)
  obtain ⟨x, hx, rfl⟩ := hv
  refine ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  intro y hy htime hradial
  by_contra hbad
  have hdouble : 2 * height x < height y := lt_of_not_ge hbad
  have hxpos : 0 < height x := hx₀_pos.trans_le hx.2.2.1
  have hypos : 0 < height y := by linarith
  have hbudget : 2 * A / height y ≤ A / height x := by
    apply (div_le_div_iff₀ hypos hxpos).2
    nlinarith [mul_le_mul_of_nonneg_left hdouble.le hA]
  have hyF : y ∈ F := by
    refine ⟨hy, htime.trans hx.2.1, ?_, ?_⟩
    · exact hx.2.2.1.trans (by linarith)
    · have hsum : A / height x + A / height x = 2 * A / height x := by ring
      linarith [hx.2.2.2]
  have hy_le := le_csSup hFbounded (mem_image_of_mem height hyF)
  linarith

end RicciFlow.Analysis

/-
# Radial selection for a nonnegative curvature function

The square-root specialization of radial doubling gives the factor-four
estimate used by Perelman's point picking. This theorem is about scalar
functions; geometric cylinder containment is a separate result.
-/

open Set

namespace RicciFlow.Analysis

/-- A bounded nonnegative curvature function admits factor-four control on a
radially controlled earlier region, retaining its precise radial budget. -/
theorem exists_radial_curvature_point
    {X T : Type*} [Preorder T] (S : Set X)
    (curvature radial : X → ℝ) (time : X → T)
    (hbounded : BddAbove (curvature '' S))
    (hnonneg : ∀ x ∈ S, 0 ≤ curvature x)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hx₀_pos : 0 < curvature x₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ x ∈ S, time x ≤ time x₀ ∧ curvature x₀ ≤ curvature x ∧
      radial x + 2 * A / Real.sqrt (curvature x) ≤
        radial x₀ + 2 * A / Real.sqrt (curvature x₀) ∧
      ∀ y ∈ S, time y ≤ time x →
        radial y ≤ radial x + A / Real.sqrt (curvature x) →
          curvature y ≤ 4 * curvature x := by
  obtain ⟨B, hB⟩ := hbounded
  have hsqrt : BddAbove ((fun x => Real.sqrt (curvature x)) '' S) := by
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sqrt_le_sqrt (hB (mem_image_of_mem curvature hx))
  obtain ⟨x, hx, htime, hheight, hbudget, hcontrol⟩ :=
    exists_radial_doubling_point S (fun x => Real.sqrt (curvature x))
      radial time hsqrt hx₀ (Real.sqrt_pos.2 hx₀_pos) hA
  have hcurv : curvature x₀ ≤ curvature x :=
    (Real.sqrt_le_sqrt_iff (hnonneg x hx)).1 hheight
  refine ⟨x, hx, htime, hcurv, hbudget, ?_⟩
  intro y hy hyt hyr
  have hle := hcontrol y hy hyt hyr
  have hsqy := Real.sq_sqrt (hnonneg y hy)
  have hsqx := Real.sq_sqrt (hnonneg x hx)
  nlinarith [Real.sqrt_nonneg (curvature y), Real.sqrt_nonneg (curvature x)]

end RicciFlow.Analysis

/-
# A controlled metric ball around a selected curvature point

Here `Q` is a bounded nonnegative function on the given closed ball. The
statement supplies the selected center, its curvature-scale radius, and both
metric inclusions used to transfer a volume lower bound to that center.
-/

open Set Metric

namespace RicciFlow.Analysis

/-- Select a controlled ball inside a marked ball and retain the exact
dimensionless radius after rescaling by the curvature at its center. -/
theorem exists_controlled_curvature_ball {X : Type*} [PseudoMetricSpace X]
    (Q : X → ℝ) (p : X) {r : ℝ} (hr : 0 < r)
    (hbound : BddAbove (Q '' closedBall p r))
    (hnonneg : ∀ z ∈ closedBall p r, 0 ≤ Q z) (hpos : 0 < Q p) :
    ∃ (y : X) (ρ : ℝ),
      Q p ≤ Q y ∧ 0 < ρ ∧ dist y p + 2 * ρ ≤ r ∧
      ρ * Real.sqrt (Q y) = r * Real.sqrt (Q p) / 2 ∧
      ball y ρ ⊆ ball p r ∧ (∀ z ∈ ball y ρ, Q z ≤ 4 * Q y) ∧
      ball p r ⊆ ball y (2 * r) := by
  let A := r * Real.sqrt (Q p) / 2
  have hp_sqrt : 0 < Real.sqrt (Q p) := Real.sqrt_pos.2 hpos
  have hA : 0 < A := by dsimp [A]; positivity
  have horig : 2 * A / Real.sqrt (Q p) = r := by
    dsimp [A]
    field_simp [hp_sqrt.ne']
  obtain ⟨y, _, _, hyQ, hroom, hcontrol⟩ :=
    exists_radial_curvature_point (closedBall p r) Q (fun z => dist z p)
      (fun _ => (0 : ℕ)) hbound hnonneg (mem_closedBall_self hr.le) hpos hA.le
  let ρ := A / Real.sqrt (Q y)
  have hy_sqrt : 0 < Real.sqrt (Q y) := Real.sqrt_pos.2 (hpos.trans_le hyQ)
  have hρ : 0 < ρ := div_pos hA hy_sqrt
  have hbudget : dist y p + 2 * ρ ≤ r := by
    simp only [dist_self, zero_add] at hroom
    rw [horig] at hroom
    simpa only [ρ, mul_div_assoc] using hroom
  have hcontained : ball y ρ ⊆ ball p r := by
    intro z hz
    have hd : dist z y < ρ := hz
    exact mem_ball.2 (by linarith [dist_triangle z y p])
  refine ⟨y, ρ, hyQ, hρ, hbudget, ?_, hcontained, ?_, ?_⟩
  · exact div_mul_cancel₀ _ hy_sqrt.ne'
  · intro z hz
    apply hcontrol z (ball_subset_closedBall (hcontained hz)) (le_refl _)
    have hd : dist z y < ρ := hz
    change dist z p ≤ dist y p + ρ
    linarith [dist_triangle z y p]
  · intro z hz
    have hd : dist z p < r := hz
    exact mem_ball.2 (by linarith [dist_triangle_right z y p])

-- End of exists_controlled_curvature_ball

end RicciFlow.Analysis
