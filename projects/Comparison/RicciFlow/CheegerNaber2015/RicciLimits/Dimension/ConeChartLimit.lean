/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.BasedChartScales
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedApproximation
import RicciFlow.CheegerNaber2015.RicciLimits.TangentStrata

/-! Identification of a prescribed limit through based charts on expanding balls. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
universe u
namespace Metric

/-- A marked relation covering the two closed balls gives an open-ball approximation
with the center matched exactly and the same error. -/
theorem BallCorrespondence.exists_pointed_openBall_map
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {R e : ℝ}
    (hR : 0 < R) (C : BallCorrespondence o p R e) :
    ∃ F : ball o R → Y, F ⟨o, mem_ball_self hR⟩ = p ∧
      (∀ x z, |dist (F x) (F z) - dist x z| ≤ e) ∧
      ∀ y ∈ ball p (R - e), ∃ x, dist (F x) y ≤ e := by
  classical
  choose G hG using fun x : ball o R =>
    C.cover_left x.val (show dist x.val o ≤ R from (mem_ball.mp x.property).le)
  let F (x : ball o R) := if x.val = o then p else G x
  have H x : C.rel x.val (F x) := by
    by_cases h : x.val = o
    · simpa only [F, ite_eq_left h, h] using C.center
    · simpa only [F, ite_eq_right h] using hG x
  refine ⟨F, by simp [F], fun x y => ?_, fun y hy => ?_⟩
  · rw [abs_sub_comm]
    exact C.distortion (H x) (H y)
  · have he := (abs_nonneg _).trans (C.distortion C.center C.center)
    obtain ⟨a, ha⟩ := C.cover_right y
      (show dist y p ≤ R from (mem_ball.mp hy).le.trans (by linarith))
    have hh := (abs_le.mp (C.distortion ha C.center)).2
    have hx : a ∈ ball o R := by
      change dist a o < R
      linarith only [hh, show dist y p < R - e from hy]
    refine ⟨⟨a, hx⟩, ?_⟩
    have hh' := (abs_le.mp (C.distortion (H ⟨a, hx⟩) ha)).1
    change -e ≤ dist a a - dist (F ⟨a, hx⟩) y at hh'
    simpa only [dist_self, zero_sub, neg_le_neg_iff] using hh'

/-- Expanding cone charts with vanishing absolute error make their cone models
converge to the same pointed limit as the original spaces. -/
theorem TendstoPointedGromovHausdorff.isKSymmetric_of_expanding_charts
    {A : ℕ → Type u} [∀ i, MetricSpace (A i)] {p : ∀ i, A i}
    {T : Type*} [MetricSpace T] [ProperSpace T] {z : T} (h : TendstoPointedGromovHausdorff A p z)
    {k : ℕ} {R : ℕ → ℝ≥0} {ε : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hε : ∀ i, 0 ≤ ε i)
    (htop : Tendsto (fun i => (R i : ℝ)) atTop atTop)
    (hzero : Tendsto (fun i => ε i * (R i : ℝ)) atTop (𝓝 0))
    (hcharts : ∀ i, HasBasedConeChart k (ε i) (R i) (p i)) : IsKSymmetric k T := by
  choose Z mZ cZ f hf using hcharts
  let C i := BallCorrespondence.ofBallMap (R i).property (mul_nonneg (hε i) (R i).property)
    (f i) (hf i).center (hf i).distortion (hf i).dense
  choose F hF₀ hFd hFn using fun i =>
    (C i).exists_pointed_openBall_map (show 0 < (R i : ℝ) from hR i)
  have hT := tendstoPointedGromovHausdorff_of_approximation_chain (fun i => SplitCone k (Z i))
    A (fun _ => SplitCone.vertex) p z h (fun i => (R i : ℝ)) (fun i => 3 * (ε i * R i))
    (fun i => hR i) htop (by simpa using tendsto_const_nhds.mul hzero)
    F hF₀ hFd hFn
  obtain ⟨Z', mZ', cZ', e, _⟩ := SplitCone.exists_pointed_model_of_limit k Z z hT
  exact ⟨Z', mZ', cZ', ⟨e⟩⟩

end Metric
