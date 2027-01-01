import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.EuclideanCenter

/-! The exact Euclidean neighborhood selected inside a finite-ball convergence. -/
noncomputable section
open Metric Filter Set GromovHausdorff
open scoped Topology NNReal
namespace Metric

/-- Trim an open-ball approximation to a compact GH estimate for the interior ball. -/
theorem HasOpenBallApproximation.ghDistClosedBalls_le {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] {p : X} {q : Y} {r : ℝ≥0} {R e : ℝ}
    (H : HasOpenBallApproximation p q R e) (he : 0 ≤ e) (her : e ≤ r) (hR : (r : ℝ) + 2 * e < R)
    (hseg : ∀ x : X, ∃ γ : Path p x, ∀ s t, dist (γ s) (γ t) = dist s t * dist p x) :
    ghDistClosedBalls p q r ≤ 2 * e + 9 * e / 2 := by
  let S := (r : ℝ) + 2 * e
  have hS : (r : ℝ) ≤ S := by dsimp [S]; linarith
  obtain ⟨F, hb, hd, hn⟩ := H
  let inc (x : closedBall p S) : ball p R := ⟨x.val, x.property.trans_lt hR⟩
  apply ghDist_closedBall_le_of_source_radial_geodesics p q r.property hS her hseg
    (F ∘ inc) (hb _ rfl) (fun a b => hd (inc a) (inc b))
  intro y hy
  obtain ⟨x, hx⟩ := hn y (show y ∈ ball q (R-e) from (show dist y q ≤ r from hy).trans_lt
    (by linarith))
  let o : ball p R := ⟨p, mem_ball_self (r.property.trans_lt (hS.trans_lt hR))⟩
  have hh := (abs_le.mp (hd x o)).1
  rw [hb o rfl] at hh
  change -e ≤ dist (F x) q - dist x.val p at hh
  have hxs : x.val ∈ closedBall p S := by
    change dist x.val p ≤ (r : ℝ) + 2*e
    linarith [dist_triangle (F x) y q, (show dist y q ≤ r from hy)]
  exact ⟨⟨x.val, hxs⟩, hx⟩

/-- A compact GH distance of zero to a Euclidean ball determines its marked center
and an isometry of the entire open subball. -/
theorem exists_centered_openBall_isometry_of_ghDistClosedBalls_zero
    {X E : Type*} [MetricSpace X] [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {p : X} {r : ℝ≥0} (hr : 0 < r) (H : ghDistClosedBalls p (0 : E) r = 0) :
    ∃ e : ball p (r : ℝ) ≃ᵢ ball (0 : E) (r : ℝ), (e ⟨p, mem_ball_self hr⟩).val = 0 := by
  let o : closedBall p (r : ℝ) := ⟨p, mem_closedBall_self r.property⟩
  let z : closedBall (0 : E) (r : ℝ) := ⟨0, mem_closedBall_self r.property⟩
  let : Nonempty (closedBall p (r : ℝ)) := ⟨o⟩
  let : Nonempty (closedBall (0 : E) (r : ℝ)) := ⟨z⟩
  obtain ⟨J⟩ : Nonempty (closedBall p (r : ℝ) ≃ᵢ closedBall (0 : E) (r : ℝ)) :=
    toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp (dist_eq_zero.mp H)
  have hJ : J o = z := by
    apply Subtype.ext
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply norm_le_of_dist_closedBall_zero_le r.property (by norm_num)
    intro x hx
    let x' : closedBall (0 : E) (r : ℝ) := ⟨x, hx⟩
    change dist (J o) x' ≤ (r : ℝ) + 0
    rw [← J.apply_symm_apply x', J.dist_eq, add_zero, dist_comm]
    exact (J.symm x').property
  let src : ball p (r : ℝ) → closedBall p (r : ℝ) := inclusion ball_subset_closedBall
  let tgt : ball (0 : E) (r : ℝ) → closedBall (0 : E) (r : ℝ) := inclusion ball_subset_closedBall
  let toF (x : ball p (r : ℝ)) : ball (0 : E) (r : ℝ) := ⟨J (src x), by
    change dist (J (src x)) z < (r : ℝ); rw [← hJ, J.dist_eq]; exact x.property⟩
  let invF (x : ball (0 : E) (r : ℝ)) : ball p (r : ℝ) := ⟨J.symm (tgt x), by
    change dist (J.symm (tgt x)) o < (r : ℝ); rw [← J.dist_eq, J.apply_symm_apply, hJ]
    exact x.property⟩
  let e : ball p (r : ℝ) ≃ᵢ ball (0 : E) (r : ℝ) :=
    ⟨⟨toF, invF, fun x => Subtype.ext
        (congrArg (fun a : closedBall p (r : ℝ) => a.val) (J.symm_apply_apply (src x))),
      fun x => Subtype.ext (congrArg (fun a : closedBall (0 : E) (r : ℝ) => a.val)
        (J.apply_symm_apply (tgt x)))⟩,
      fun x y => J.isometry (src x) (src y)⟩
  exact ⟨e, congrArg Subtype.val hJ⟩

end Metric
