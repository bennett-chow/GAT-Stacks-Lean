/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.ExponentialDifferentialEstimate
import RicciFlow.Geometry.LieGroup.SmoothDevelopmentCoframe
import RicciFlow.Analysis.Normed.Operator.NearIdentityEquiv
import DifferentialGeometry.Analysis.Calculus.Inverse.ContinuousLinearMapNeumann

/-! # Actual inverse differential bounds for the Lie-group exponential

On a ball whose radius times the actual bracket norm is at most one quarter,
the actual left-trivialized exponential differential is invertible with inverse
norm at most two. The exponential is an actual local diffeomorphism throughout
that ball. No global injectivity or simple connectedness is assumed.
-/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The actual logarithmic exponential derivative is invertible and its
actual inverse has norm at most two on the bracket-normalized small ball. -/
theorem exp_leftTrivializedDifferential_inverse_bound (x : E)
    (hx : ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ ≤ 1 / 4) :
    let T : E →L[ℝ] E := leftTrivializedDifferential (I := I)
      (J := 𝓘(ℝ, E)) (fun y : E => exp (I := I) (G := G) y) x
    T.IsInvertible ∧ ‖T.inverse‖ ≤ 2 := by
  intro T
  have he : Real.exp (‖tangentBracket (I := I) (G := G)‖ * ‖x‖) ≤ 4 / 3 := by
    apply (Real.exp_le_exp.mpr hx).trans
    have hh := Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hclose : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
    have hh := norm_leftTrivializedDifferential_exp_sub_id_le (I := I) (G := G) x
    change ‖T - ContinuousLinearMap.id ℝ E‖ ≤ _ at hh
    linarith
  have hInv : T.IsInvertible := ContinuousLinearMap.invertible_of_id_sub
    (by rw [norm_sub_rev]; exact hclose.trans_lt (by norm_num))
  refine ⟨hInv, ?_⟩
  obtain ⟨e, he⟩ := hInv
  rw [← he, ContinuousLinearMap.inverse_equiv]
  have hh := (e.norm_bounds_of_sub_id_le (by norm_num : (1 / 2 : ℝ) < 1)
    (by rw [he]; exact hclose)).2.1
  norm_num at hh ⊢
  exact hh

/-- The actual exponential is locally a smooth diffeomorphism at every
point of the same uniform bracket-normalized region. -/
theorem isLocalDiffeomorphAt_exp_of_bracket_norm_le (x : E)
    (hx : ‖tangentBracket (I := I) (G := G)‖ * ‖x‖ ≤ 1 / 4) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (fun y : E => exp (I := I) (G := G) y) x := by
  obtain ⟨e, he⟩ := (exp_leftTrivializedDifferential_inverse_bound x hx).1
  apply isLocalDiffeomorphAt_of_leftTrivializedDifferential_equiv
    (fun y : E => exp (I := I) (G := G) y) contMDiff_exp x e
  intro v
  exact (congrArg (fun T : E →L[ℝ] E => T v) he).symm

/-- A bracket-normalized ball is an actual local-diffeomorphism domain of
exp; this statement asserts no global injectivity on the ball. -/
theorem isLocalDiffeomorphOn_exp_ball {r : ℝ}
    (hr : ‖tangentBracket (I := I) (G := G)‖ * r ≤ 1 / 4) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (fun y : E => exp (I := I) (G := G) y)
      (Metric.ball (0 : E) r) := by
  intro x
  apply isLocalDiffeomorphAt_exp_of_bracket_norm_le (I := I) (G := G) (x : E)
  have hx : ‖(x : E)‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using x.property
  exact (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)).trans hr

end LieGroup
