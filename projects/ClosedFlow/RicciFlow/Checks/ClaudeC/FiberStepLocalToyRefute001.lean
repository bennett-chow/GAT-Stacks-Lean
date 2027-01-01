import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Toy refutation check for the (κ3b-ii) children (Lane C)

`CentredLimitWindowFiberStepLocalChildren.lean` (read only, owned by another worker) closes
(κ3b-ii) over three children, (a) `WindowLinkWorldlineStatement`, (b)
`SliceChartEDistLeStatement`, (c) `RiemannianUniformBallStatement`, all three proved in that
file. These toys check the direction and the load-bearing hypotheses.

* (a) `worldline_needs_timeIndependence`: two space-time charts of the static flow `ℝ × ℝ` that
  agree at time `-1/2` but not at `-5/8`, one of them drifting with time. Uniqueness of worldlines
  needs `TransitionsTimeIndependent`, which (a) assumes. With it (both charts static) they agree.
* (b) `slice_edist_le` and `not_slice_edist_ge`: an injective local isometry from two disjoint
  chart components into `ℝ` does not increase distance (chart distance across components is `⊤`),
  but the reverse inequality fails. So `≤` is the only true direction, and the proof of (b)
  handles `⊤` by `le_top`, as it does.
* (c) `uniformBall_metric`: the metric-space analogue of (c) holds in every pseudometric space.
-/

namespace RicciFlowToy.FiberStepLocalCheck

open Set Metric

/-! ## (a) worldlines -/

/-- The static chart `χ(b, t) = (b, t)`. -/
noncomputable def χ (b t : ℝ) : ℝ × ℝ := (b, t)

/-- A drifting chart `c(b, t) = (b + t + 1/2, t)`: not time-independent. -/
noncomputable def drift (b t : ℝ) : ℝ × ℝ := (b + t + 1 / 2, t)

theorem worldline_needs_timeIndependence :
    χ 0 (-1 / 2) = drift 0 (-1 / 2) ∧ χ 0 (-5 / 8) ≠ drift 0 (-5 / 8) := by
  refine ⟨by norm_num [χ, drift], fun h => ?_⟩
  have := congrArg Prod.fst h
  norm_num [χ, drift] at this

theorem worldline_static (b b' : ℝ) (h : χ b (-1 / 2) = χ b' (-1 / 2)) :
    χ b (-5 / 8) = χ b' (-5 / 8) := by
  have := congrArg Prod.fst h
  simp only [χ] at this ⊢
  rw [this]

/-! ## (b) slice maps do not increase distance -/

/-- Chart distance on two components `Bool × ℝ`: `⊤` across components. -/
noncomputable def dchart (p q : Bool × ℝ) : ENNReal :=
  if p.1 = q.1 then edist p.2 q.2 else ⊤

/-- The slice map: the second component is translated by `10`. -/
noncomputable def ι (p : Bool × ℝ) : ℝ := if p.1 then p.2 + 10 else p.2

theorem ι_injective_on_components : ∀ p q : Bool × ℝ, p.1 = q.1 → ι p = ι q → p = q := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hij h
  simp only at hij
  subst hij
  cases i <;> simp only [ι, ite_true, Bool.false_eq_true, ite_false] at h <;>
    simp only [Prod.mk.injEq, true_and] <;> linarith

theorem slice_edist_le (p q : Bool × ℝ) : edist (ι p) (ι q) ≤ dchart p q := by
  unfold dchart
  split_ifs with h
  · rcases p with ⟨i, a⟩
    rcases q with ⟨j, b⟩
    simp only at h
    subst h
    cases i
    · simp [ι]
    · simp [ι, edist_dist, Real.dist_eq]
  · exact le_top

theorem not_slice_edist_ge :
    ¬ ∀ p q : Bool × ℝ, dchart p q ≤ edist (ι p) (ι q) := by
  intro h
  have := h (false, 0) (true, 0)
  simp only [dchart, Bool.false_eq_true, ite_false, top_le_iff] at this
  exact edist_ne_top _ _ this

/-! ## (c) uniform balls -/

theorem uniformBall_metric {M : Type*} [PseudoMetricSpace M] (p : M) (U : Set M)
    (hU : U ∈ nhds p) : ∃ r : ℝ, 0 < r ∧ ∃ V ∈ nhds p, ∀ y ∈ V, ball y r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, ball p (ε / 2), ball_mem_nhds p (half_pos hε), ?_⟩
  intro y hy z hz
  apply hball
  rw [mem_ball] at hy hz ⊢
  calc dist z p ≤ dist z y + dist y p := dist_triangle z y p
    _ < ε / 2 + ε / 2 := add_lt_add hz hy
    _ = ε := add_halves ε

end RicciFlowToy.FiberStepLocalCheck
