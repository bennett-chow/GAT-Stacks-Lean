import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.Coefficients

/-! Radius-dependent local Lipschitz control of the metric on the punctured cover. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0))
include H ha

theorem eventually_lipschitz_inward_coefficients {x : V} {r : ℝ}
    (hr : r < ‖x‖) (hb : ‖x‖ + r < b) :
    ∀ᶠ i in atTop, LipschitzOnWith (ε/(‖x‖-r)).toNNReal
      (pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q)) (closedBall x r) := by
  have hpos := sub_pos.mpr hr
  filter_upwards [ha.eventually_lt_const hpos] with i hi
  let G := pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q)
  have hroom {z : V} (hz : z ∈ closedBall x r) : ‖x‖-r ≤ ‖z‖ ∧ ‖z‖ < b := by
    have hh := abs_norm_sub_norm_le z x
    rw [←dist_eq_norm] at hh
    exact ⟨by linarith [(abs_le.mp hh).1,mem_closedBall.mp hz],
      by linarith [(abs_le.mp hh).2,mem_closedBall.mp hz]⟩
  have hpun {z : V} (hz : z ∈ closedBall x r) := norm_pos_iff.mp (hpos.trans_le (hroom hz).1)
  have hmem {z : V} (hz : z ∈ closedBall x r) : roundShellCover Q z ∈ (P i).source := by
    apply (H i).source
    change a i < (roundShellCover Q z).1.val ∧ (roundShellCover Q z).1.val < b
    rw [roundShellCover_radius _ _ (hpun hz)]
    exact ⟨hi.trans_le (hroom hz).1,(hroom hz).2⟩
  obtain ⟨ho,hsm⟩ := cartesian_shell_map_domain Q (P i)
  apply (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro z hz
    exact ((contDiffOn_pullback_metric_coefficients (g i) ho hsm).contDiffAt
      (ho.mem_nhds ⟨hpun hz,hmem hz⟩)).differentiableAt (by simp)
  · intro z hz
    have hh := (H i).cartesian z (hpun hz) (hmem hz)
    change ‖G z-cartesianFlatMetric‖ + ‖z‖ * ‖fderiv ℝ G z‖ ≤ ε at hh
    change ‖fderiv ℝ G z‖ ≤ _
    refine le_trans ((le_div_iff₀ hpos).mpr ?_) (Real.le_coe_toNNReal _)
    nlinarith only [hh,norm_nonneg (G z-cartesianFlatMetric),
      mul_le_mul_of_nonneg_right (hroom hz).1 (norm_nonneg (fderiv ℝ G z))]

variable {U : Ultrafilter ℕ} {G : V → MetricCoefficients 4}

theorem IsInwardCoefficientLimit.lipschitzOn_closedBall (L : IsInwardCoefficientLimit g P U b G)
    (hU : (U : Filter ℕ) ≤ atTop) {x : V} {r : ℝ} (hr : r < ‖x‖) (hb : ‖x‖ + r < b) :
    LipschitzOnWith (ε/(‖x‖-r)).toNNReal G (closedBall x r) := by
  have hpt {z : V} (hz : z ∈ closedBall x r) : z ≠ 0 ∧ ‖z‖ < b := by
    have hh := abs_norm_sub_norm_le z x
    rw [←dist_eq_norm] at hh
    exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp hh).1,mem_closedBall.mp hz]),
      by linarith [(abs_le.mp hh).2,mem_closedBall.mp hz]⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  exact le_of_tendsto ((L z (hpt hz).1 (hpt hz).2).dist (L w (hpt hw).1 (hpt hw).2))
    (hU ((eventually_lipschitz_inward_coefficients H ha hr hb).mono fun i hi =>
      hi.dist_le_mul z hz w hw))

theorem IsInwardCoefficientLimit.continuousOn (L : IsInwardCoefficientLimit g P U b G)
    (hU : (U : Filter ℕ) ≤ atTop) : ContinuousOn G (openCartesianAnnulus 0 b) := by
  intro x hx
  change 0 < ‖x‖ ∧ ‖x‖ < b at hx
  let r := min ‖x‖ (b-‖x‖) / 2
  have hr : 0 < r := half_pos (lt_min hx.1 (sub_pos.mpr hx.2))
  have h' : r < min ‖x‖ (b-‖x‖) := half_lt_self (lt_min hx.1 (sub_pos.mpr hx.2))
  have hl := L.lipschitzOn_closedBall H ha hU (x := x) (r := r)
    (h'.trans_le (min_le_left ..)) (by linarith [h'.trans_le (min_le_right ..)])
  exact (hl.continuousOn.continuousAt (closedBall_mem_nhds _ hr)).continuousWithinAt

end DifferentialGeometry.FourManifold
