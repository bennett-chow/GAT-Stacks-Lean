/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # A uniform metric neighborhood and a bi-Lipschitz middle coordinate ball -/

noncomputable section
open Set Metric Manifold
open scoped ENNReal Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {x : M} {m L : ℝ}

/-- A unit harmonic chart with quadratic length factors m,L contains the
ambient ball of radius m/2 inside its middle coordinate ball. Forward and
reverse distance control are uniform all the way to its closed middle ball. -/
theorem IsChart.middleBall (h : IsChart g x 1 φ)
    (hE : IsUniformlyEllipticOn g φ (ball 0 1) m L) :
    riemannianBallOf g x (m / 2) ⊆ φ '' closedBall 0 (1 / 2) ∧
    (∀ z ∈ ball (0 : Coordinates n) 1, ∀ w ∈ ball (0 : Coordinates n) 1,
      riemannianEDistOf g (φ z) (φ w) ≤ ENNReal.ofReal L * edist z w) ∧
    ∀ z ∈ closedBall (0 : Coordinates n) (1 / 2), ∀ w ∈ closedBall (0 : Coordinates n) (1 / 2),
      edist z w ≤ ENNReal.ofReal (4 / m) * riemannianEDistOf g (φ z) (φ w) := by
  refine ⟨?_, fun _ hz _ hw => h.edist_map_le hE hz hw, ?_⟩
  · intro y hy
    have hv : riemannianEDistOf g (φ 0) y < ENNReal.ofReal (1 / 2 * m) := by
      rw [h.center, show (1:ℝ) / 2 * m = m / 2 by ring]
      exact hy
    exact image_mono ball_subset_closedBall
      (h.mem_image_and_edist_symm_of_edist_lt hE 0 (by norm_num : (0:ℝ)<1/2) (by norm_num) hv).1
  · intro z hz w hw
    have hz' := mem_closedBall_zero_iff.mp hz
    have hw' := mem_closedBall_zero_iff.mp hw
    have hwS := h.source_subset (mem_ball_zero_iff.mpr (by linarith : ‖w‖ < 1))
    let D := riemannianEDistOf g (φ z) (φ w)
    by_cases hd : D < ENNReal.ofReal ((1 / 4) * m)
    · have he := (h.mem_image_and_edist_symm_of_edist_lt hE z (by norm_num : (0:ℝ)<1/4)
        (by linarith) hd).2
      rw [φ.left_inv hwS, edist_comm w z] at he
      apply he.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by norm_num) hE.lower_pos.le
    · have he : edist z w ≤ ENNReal.ofReal 1 := by
        rw [edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le z w).trans (by linarith))
      have hmul : ENNReal.ofReal 1 =
          ENNReal.ofReal (4 / m) * ENNReal.ofReal ((1 / 4) * m) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (by norm_num) hE.lower_pos.le : 0 ≤ 4 / m)]
        congr 1
        field_simp [hE.lower_pos.ne']
      exact he.trans (hmul ▸ mul_le_mul' le_rfl (le_of_not_gt hd))

end DifferentialGeometry.HarmonicRadius
