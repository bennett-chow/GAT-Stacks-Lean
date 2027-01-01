/-
No license is granted by this file.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The half - circumference threshold in a short - circle product

In the Euclidean product distance the vertical translation cover is injective
on the open ball of radius half a circumference. On the closed ball of that
radius the two opposite vertical endpoints already coincide downstairs.
-/

set_option autoImplicit false
noncomputable section

open Set Metric WithLp
open scoped ENNReal UpperHalfPlane

namespace RicciFlow.Book.CircleCover

variable {X : Type*} [MetricSpace X]

/-- The metric covering which reduces only the vertical coordinate modulo ℓ. -/
def project (ℓ : ℝ) (y : WithLp 2 (X × ℝ)) : WithLp 2 (X × AddCircle ℓ) :=
  toLp 2 (y.fst, (y.snd : AddCircle ℓ))

private theorem height_dist (x : X) (u v : ℝ) :
    dist (toLp 2 (x,u)) (toLp 2 (x,v)) = |u - v| := by
  have h := prod_dist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (toLp 2 (x,u)) (toLp 2 (x,v))
  calc
    _ = Real.sqrt (dist x x ^ 2 + dist u v ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, WithLp.fst,
        WithLp.snd, ofLp_toLp] using h
    _ = |u - v| := by simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

omit [MetricSpace X] in
private theorem same_projection_of_period (ℓ : ℝ) (x : X) (t : ℝ) :
    project ℓ (toLp 2 (x,t + ℓ / 2)) = project ℓ (toLp 2 (x,t - ℓ / 2)) := by
  have same := AddCircle.coe_add_period ℓ (t - ℓ / 2)
  rw [show t - ℓ / 2 + ℓ = t + ℓ / 2 by ring] at same
  exact congrArg (fun a : AddCircle ℓ => toLp 2 (x,a)) same

omit [MetricSpace X] in
private theorem injective_in_strip {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) :
    InjOn (@project X ℓ) {y | |y.snd - t| < ℓ / 2} := by
  let : Fact (0 < ℓ) := ⟨hℓ⟩
  have height (y : WithLp 2 (X × ℝ)) (hy : |y.snd - t| < ℓ / 2) :
      y.snd ∈ Ico (t - ℓ / 2) (t - ℓ / 2 + ℓ) := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hy
    exact ⟨by linarith,by linarith⟩
  intro p hp q hq equal
  apply ofLp_injective 2
  have horizontal := congrArg (fun y : WithLp 2 (X × AddCircle ℓ) => y.fst) equal
  refine Prod.ext (show p.fst = q.fst from horizontal) ?_
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (height p hp) (height q hq)).mp
    (congrArg WithLp.snd equal)

private theorem collision {ℓ : ℝ} (hℓ : 0 < ℓ) (x : X) (t : ℝ) :
    let p := toLp 2 (x,t + ℓ / 2)
    let m := toLp 2 (x,t - ℓ / 2)
    p ≠ m ∧ project ℓ p = project ℓ m ∧
      dist p (toLp 2 (x,t)) = ℓ / 2 ∧ dist m (toLp 2 (x,t)) = ℓ / 2 := by
  intro p m
  refine ⟨?_,same_projection_of_period ℓ x t,?_,?_⟩
  · intro h
    have h' : t + ℓ / 2 = t - ℓ / 2 := congrArg WithLp.snd h
    linarith
  · rw [height_dist, add_sub_cancel_left, abs_of_pos (half_pos hℓ)]
  · rw [height_dist, show t - ℓ / 2 - t = -(ℓ / 2) by ring, abs_neg, abs_of_pos (half_pos hℓ)]

/-- Sharp thresholds for projection of open and closed balls, with arbitrary
base and center. This includes the curvature-minus-one hyperbolic plane. -/
theorem injective_balls_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (x : X) (t r : ℝ) :
    (InjOn (@project X ℓ) (ball (toLp 2 (x,t)) r) ↔ r ≤ ℓ / 2) ∧
    (InjOn (@project X ℓ) (closedBall (toLp 2 (x,t)) r) ↔ r < ℓ / 2) := by
  obtain ⟨different,same,hi,lo⟩ := collision hℓ x t
  have bound (y : WithLp 2 (X × ℝ)) : |y.snd - t| ≤ dist y (toLp 2 (x,t)) :=
    (show dist y.snd t ≤ _ from dist_snd_le y (toLp 2 (x,t)))
  constructor
  · constructor
    · intro within
      by_contra! outside
      exact different (within (hi.trans_lt outside) (lo.trans_lt outside) same)
    · intro fit
      exact (injective_in_strip (X := X) hℓ t).mono (fun y hy => (bound y).trans_lt
        (lt_of_lt_of_le (mem_ball.mp hy) fit))
  · constructor
    · intro within
      by_contra! outside
      exact different (within (hi.trans_le outside) (lo.trans_le outside) same)
    · intro fit
      exact (injective_in_strip (X := X) hℓ t).mono (fun y hy =>
        ((bound y).trans (mem_closedBall.mp hy)).trans_lt fit)

/-- At every point above the hyperbolic plane, the open half-period ball is
injectively projected. Its closed boundary already contains a collision. -/
theorem hyperbolic_half_period {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℍ) (t : ℝ) :
    InjOn (@project ℍ ℓ) (ball (toLp 2 (x,t)) (ℓ / 2)) ∧
      ¬ InjOn (@project ℍ ℓ) (closedBall (toLp 2 (x,t)) (ℓ / 2)) := by
  obtain ⟨hopen,hclosed⟩ := injective_balls_iff hℓ x t (ℓ / 2)
  exact ⟨hopen.mpr le_rfl, fun h => (lt_irrefl _) (hclosed.mp h)⟩

end RicciFlow.Book.CircleCover
