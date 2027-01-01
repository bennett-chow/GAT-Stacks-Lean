import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ModelBalls
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ChartScale

/-! Recover the marked center of an unmarked Euclidean ball and its smaller interior balls. -/
noncomputable section
open Metric Filter Set GromovHausdorff
open scoped Topology NNReal
namespace Metric

/-- The eccentricity of x on the Euclidean ball around zero bounds its norm by the
excess over the ball radius. The same conclusion holds in every real normed space. -/
theorem norm_le_of_dist_closedBall_zero_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (x : E)
    (h : ∀ z ∈ closedBall (0 : E) R, dist x z ≤ R + δ) : ‖x‖ ≤ δ := by
  by_cases hx : x = 0
  · simpa [hx] using hδ
  have hn := norm_pos_iff.mpr hx
  let a := R / ‖x‖
  have ha : 0 ≤ a := div_nonneg hR hn.le
  have hmul : a * ‖x‖ = R := div_mul_cancel₀ _ hn.ne'
  have hz : (-a) • x ∈ closedBall (0 : E) R := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha, hmul]
  have hh := h _ hz
  rw [dist_eq_norm, neg_smul, sub_neg_eq_add,
    show x + a • x = (1+a) • x by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1+a), add_mul, one_mul, hmul] at hh
  linarith

/-- The image of the original center in any unmarked e-approximation to a Euclidean
closed ball has distance at most 2e from the Euclidean origin. -/
theorem norm_center_le_of_closedBall_approximation {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : X) {R e : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e)
    (F : closedBall p R → closedBall (0 : E) R)
    (hd : ∀ x y, |dist (F x) (F y) - dist x y| ≤ e)
    (hn : ∀ z, ∃ x, dist (F x) z ≤ e) : ‖(F ⟨p, mem_closedBall_self hR⟩ : E)‖ ≤ 2 * e := by
  let o : closedBall p R := ⟨p, mem_closedBall_self hR⟩
  apply norm_le_of_dist_closedBall_zero_le hR (by positivity)
  intro z hz
  obtain ⟨x, hx⟩ := hn ⟨z, hz⟩
  have hd' := (abs_le.mp (hd x o)).2
  change dist (F x : E) (F o : E) - dist x.val p ≤ e at hd'
  change dist (F x : E) z ≤ e at hx
  calc
    dist (F o : E) z ≤ dist (F o : E) (F x : E) + dist (F x : E) z := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm (F o : E)]; linarith [(show dist x.val p ≤ R from x.property)]

/-- A single Euclidean comparison of radius two controls every smaller interior
ball, simultaneously for all original centers, with a based approximation. -/
theorem hasOpenBallApproximation_of_euclidean_closedBall
    {X E : Type*} [MetricSpace X] [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {p q : X} {d r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hq : dist q p + r + 6 * d ≤ 2) (hgh : ghDistClosedBalls p (0 : E) 2 < d) :
    HasOpenBallApproximation q (0 : E) r (4 * d) := by
  obtain ⟨F, hFd, hFn⟩ := exists_closedBall_approximation_of_ghDistClosedBalls_lt hgh
  let o : closedBall p 2 := ⟨p, mem_closedBall_self (by norm_num)⟩
  let c : closedBall p 2 := ⟨q, by change dist q p ≤ 2; linarith⟩
  have h₀ := norm_center_le_of_closedBall_approximation p (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg (by norm_num) hd.le) F hFd hFn
  have hco := (abs_le.mp (hFd c o)).2
  change dist (F c : E) (F o : E) - dist q p ≤ 2*d at hco
  have hcn : ‖(F c : E)‖ ≤ dist q p + 6*d := by
    have htri := dist_triangle (F c : E) (F o : E) 0
    simp only [dist_zero_right] at htri
    change ‖(F o : E)‖ ≤ 2*(2*d) at h₀
    linarith
  let inc (x : ball q r) : closedBall p 2 := ⟨x.val, by
    change dist x.val p ≤ 2
    linarith [dist_triangle x.val q p, (show dist x.val q < r from x.property)]⟩
  refine ⟨fun x => (F (inc x) : E) - (F c : E), fun x hx => ?_, fun x y => ?_, ?_⟩
  · change (F (inc x) : E) - (F c : E) = 0
    rw [show inc x = c from Subtype.ext hx, sub_self]
  · change |dist ((F (inc x) : E) - (F c : E)) ((F (inc y) : E) - (F c : E)) - dist x y| ≤ _
    rw [dist_sub_right]
    exact (hFd (inc x) (inc y)).trans (by linarith)
  · intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have hzD : z + (F c : E) ∈ closedBall (0 : E) 2 := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le z (F c : E)]
    obtain ⟨x, hx⟩ := hFn ⟨z + (F c : E), hzD⟩
    change dist (F x : E) (z + (F c : E)) ≤ 2*d at hx
    have hh := (abs_le.mp (hFd x c)).1
    change -(2*d) ≤ dist (F x : E) (F c : E) - dist x.val q at hh
    have hxc : x.val ∈ ball q r := by
      have ht := dist_triangle (F x : E) (z + (F c : E)) (F c : E)
      rw [dist_add_self_left] at ht
      change dist x.val q < r
      linarith
    refine ⟨⟨x.val, hxc⟩, ?_⟩
    change dist ((F x : E) - (F c : E)) z ≤ 4*d
    rw [dist_eq_norm] at hx ⊢
    convert hx.trans (by linarith : 2*d ≤ 4*d) using 2
    abel

end Metric
