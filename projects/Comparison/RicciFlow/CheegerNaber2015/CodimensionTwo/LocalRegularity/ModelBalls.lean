import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ConeRank
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ConeChartLimit

/-! Compact observation balls and pointed limits of the very same varying cone models. -/
noncomputable section
open Metric Set Filter GromovHausdorff
open scoped Topology NNReal
namespace Metric

/-- A based compact-ball approximation bounds the unmarked GH distance for the specified model. -/
theorem IsBasedBallApproximation.ghDistClosedBalls_le {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] {p : X} {q : Y}
    {R : ℝ≥0} {ε : ℝ} {f : closedBall p R → closedBall q R}
    (h : IsBasedBallApproximation R.property f ε) : ghDistClosedBalls p q R ≤ ε / 2 + ε := by
  let : Nonempty (closedBall p R) := ⟨⟨p, mem_closedBall_self R.property⟩⟩
  let : Nonempty (closedBall q R) := ⟨⟨q, mem_closedBall_self R.property⟩⟩
  have H : ghDist (closedBall p R) (closedBall q R) ≤ 0 + ε / 2 + ε := by
    apply ghDist_le_of_approx_subsets (s := univ) (fun x => f x.val)
    · intro x; exact ⟨x, mem_univ _, by simp⟩
    · intro y
      obtain ⟨x, hx⟩ := h.dense y
      exact ⟨⟨x, mem_univ _⟩, (dist_comm y (f x)).trans_le hx⟩
    · intro x y
      change |dist x.val y.val - dist (f x.val) (f y.val)| ≤ ε
      rw [abs_sub_comm]; exact h.distortion _ _
  exact H.trans (by linarith)

/-- On pointed convergence to a radially geodesic target, every positive closed
ball converges in unpointed GH distance. All distances are ambient. -/
theorem TendstoPointedGromovHausdorff.tendsto_ghDistClosedBalls_of_radial_target
    {M : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, ProperSpace (M i)] {p : ∀ i, M i}
    {X : Type*} [MetricSpace X] [ProperSpace X] {o : X} (h : TendstoPointedGromovHausdorff M p o)
    (hseg : ∀ a : X, ∃ γ : Path o a, ∀ s t, dist (γ s) (γ t) = dist s t * dist o a)
    {R : ℝ≥0} (hR : 0 < R) : Tendsto (fun i => ghDistClosedBalls (p i) o R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min ((R : ℝ) / 2) (ε / 10)
  have hR' : 0 < (R : ℝ) := hR
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδR : δ ≤ R := (min_le_left _ _).trans (by linarith)
  have hδε : δ ≤ ε / 10 := min_le_right _ _
  filter_upwards [h.eventually_ballCorrespondence (R := 2 * R) (by positivity) hδ] with i ⟨C⟩
  obtain ⟨f, hf⟩ := C.symm.exists_based_ballMap (R := (R : ℝ)) R.property
    (by linarith only [hR']) hδR (by linarith only [hδR]) hseg
  have he := hf.ghDistClosedBalls_le
  rw [ghDistClosedBalls_comm] at he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ ghDistClosedBalls (p i) o R from dist_nonneg)]
  linarith

/-- Keep the links in a sequence of expanding maps, so their unscaled model
balls can subsequently be compared with the original compact observation balls. -/
theorem TendstoPointedGromovHausdorff.of_expanding_based_ball_maps
    {M A : ℕ → Type*} [∀ i, MetricSpace (M i)] [∀ i, MetricSpace (A i)]
    {p : ∀ i, M i} {q : ∀ i, A i} {X : Type*} [MetricSpace X] {o : X}
    (h : TendstoPointedGromovHausdorff M p o) {R ε : ℕ → ℝ} (hR : ∀ i, 0 < R i)
    (htop : Tendsto R atTop atTop) (hε : ∀ i, 0 ≤ ε i) (hzero : Tendsto ε atTop (𝓝 0))
    (hf : ∀ i, ∃ f : closedBall (q i) (R i) → closedBall (p i) (R i),
      IsBasedBallApproximation (hR i).le f (ε i)) : TendstoPointedGromovHausdorff A q o := by
  choose f hF using hf
  let C i := BallCorrespondence.ofBallMap (hR i).le (hε i) (f i) (hF i).center
    (hF i).distortion (hF i).dense
  choose F hF₀ hFd hFn using fun i => (C i).exists_pointed_openBall_map (hR i)
  exact tendstoPointedGromovHausdorff_of_approximation_chain A M q p o h R (fun i => 3 * ε i)
    hR htop (by simpa using tendsto_const_nhds.mul hzero) F hF₀ hFd hFn

end Metric
