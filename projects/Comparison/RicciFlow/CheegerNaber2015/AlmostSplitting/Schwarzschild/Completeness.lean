/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.DistanceCoordinates
import Mathlib.Analysis.Normed.Module.Connected

/-! # Completeness of the native Schwarzschild product metric -/

noncomputable section

open Bundle Manifold Set TopologicalSpace Metric
open scoped ContDiff Manifold RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Schwarzschild

def parametrize (x : E2 × Direction × ℝ) : chartDomain :=
  toCartesian ⟨x.1,x.2.1,x.2.2⟩

theorem continuous_parametrize : Continuous parametrize := by
  apply Continuous.subtype_mk
  change Continuous (fun x : E2 × Direction × ℝ => WithLp.toLp 2
    (x.1,Real.exp x.2.2 • x.2.1.val))
  exact (WithLp.prod_continuous_toLp 2 E2 E3).comp
    (continuous_fst.prodMk ((Real.continuous_exp.comp (continuous_snd.comp continuous_snd)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))

theorem surjective_parametrize : Function.Surjective parametrize := by
  intro z
  let x := ofCartesian z
  exact ⟨(x.plane,x.direction,x.axial),cartesian_right_inv z⟩

instance : SigmaCompactSpace chartDomain := by
  apply isSigmaCompact_univ_iff.mp
  rw [← surjective_parametrize.range_eq]
  exact isSigmaCompact_range continuous_parametrize

instance : PathConnectedSpace chartDomain := by
  have hdim : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]; norm_num [finrank_euclideanSpace_fin]
  let : PathConnectedSpace Direction :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hdim 0 zero_le_one)
  exact surjective_parametrize.pathConnectedSpace continuous_parametrize

theorem model_finrank : Module.finrank ℝ Model = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (E2 × E3)).finrank_eq,Module.finrank_prod]
  norm_num [finrank_euclideanSpace_fin]

/-- A proper Lipschitz exhaustion. The absolute axial coordinate controls
both the zero and infinite ends of the punctured spherical coordinate. -/
def exhaustion (m : ℝ) (z : chartDomain) : ℝ := max (cartRadius m z.val) |axial z|

theorem continuous_exhaustion (m : ℝ) : Continuous (exhaustion m) :=
  (contMDiff_radius m).continuous.max contMDiff_axial.continuous.abs

theorem exhaustion_sublevel_compact {m : ℝ} (hm : 0 < m) (c : ℝ) :
    IsCompact {z : chartDomain | exhaustion m z ≤ c} := by
  let B := Real.sqrt (4 * m * |c|)
  let K := (closedBall (0 : E2) B) ×ˢ ((univ : Set Direction) ×ˢ Icc (-c) c)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_univ.prod isCompact_Icc)
  apply (hK.image continuous_parametrize).of_isClosed_subset
    (isClosed_le (continuous_exhaustion m) continuous_const)
  intro z hz
  let x := ofCartesian z
  have hrc : cartRadius m z.val ≤ c := (le_max_left _ _).trans hz
  have htc : |axial z| ≤ c := (le_max_right _ _).trans hz
  refine ⟨(x.plane,x.direction,x.axial),⟨?_,mem_univ _,?_⟩,cartesian_right_inv z⟩
  · rw [mem_closedBall,dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    have h := ((div_le_iff₀ (show 0 < 4 * m by positivity)).mp
      (show ‖planeL z.val‖ ^ 2 / (4 * m) ≤ c - m by
        rw [cartRadius_eq] at hrc; linarith))
    change ‖planeL z.val‖ ^ 2 ≤ 4 * m * |c|
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) hm.le,sq_nonneg m]
  · rw [axial_eq] at htc
    exact abs_le.mp htc

theorem exhaustion_dist_lower {m : ℝ} (hm : 0 < m) (x y : chartDomain) :
    ENNReal.ofReal |exhaustion m x - exhaustion m y| ≤ riemannianEDistOf (metric m hm) x y := by
  apply (ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_max _ _ _ _)).trans
  rw [ENNReal.ofReal_max]
  exact max_le (radius_dist_lower hm x y)
    ((ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)).trans (axial_dist_lower hm x y))

/-- The metric is complete for every positive mass. -/
theorem metric_complete {m : ℝ} (hm : 0 < m) : RiemannianMetricComplete (metric m hm) :=
  RiemannianMetricComplete.of_properFun (exhaustion_sublevel_compact hm) (exhaustion_dist_lower hm)

end DifferentialGeometry.Schwarzschild
