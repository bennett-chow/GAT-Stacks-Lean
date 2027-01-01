import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Profile
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! First and second derivative bounds of the fixed clipped Euclidean radius. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- The clipping is constant near the Euclidean origin, so the profile is globally smooth. -/
theorem contDiff_clipped_cartesian_radius :
    ContDiff ℝ ∞ (fun z : V => collarRadiusProfile ‖z‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (5 / 4:ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ) < 1))]
      with w hw
    exact collarRadiusProfile_low ((mem_ball_zero_iff.mp hw).le.trans (by norm_num))
  · exact contDiff_collarRadiusProfile.contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- Universal bounds on the fixed value and its true Cartesian first and second derivatives. -/
theorem exists_clipped_cartesian_jet_bounds :
    let v := fun z : V => collarRadiusProfile ‖z‖
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ z ∈ closedBall 0 2,
      ‖v z‖ ≤ A ∧ ‖fderiv ℝ v z‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ C := by
  intro v
  have hv := contDiff_clipped_cartesian_radius
  have hj : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have K := isCompact_closedBall (0 : V) (2:ℝ)
  obtain ⟨A,hA⟩ := K.exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨B,hB⟩ := K.exists_bound_of_continuousOn hj.continuous.continuousOn
  obtain ⟨C,hC⟩ := K.exists_bound_of_continuousOn (hj.continuous_fderiv (by simp)).continuousOn
  exact ⟨max A 0,max B 0,max C 0,le_max_right ..,le_max_right ..,le_max_right ..,
    fun z hz => ⟨(hA z hz).trans (le_max_left ..),(hB z hz).trans (le_max_left ..),
      (hC z hz).trans (le_max_left ..)⟩⟩

/-- At middle radii a genuine Euclidean unit vector sees unit slope. -/
theorem exists_unit_slope_clipped_cartesian_radius {z : V} (hz : ‖z‖ ∈ Ioo (11 / 8 : ℝ) (13 / 8)) :
    ∃ w : V, ‖w‖ = 1 ∧ fderiv ℝ (fun y : V => collarRadiusProfile ‖y‖) z w = 1 := by
  have hp : 0 < ‖z‖ := by linarith [hz.1]
  have h : (fun y : V => collarRadiusProfile ‖y‖) =ᶠ[𝓝 z] norm := by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)]
      with y hy using collarRadiusProfile_middle ⟨hy.1.le,hy.2.le⟩
  refine ⟨‖z‖⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  · have hd := (contDiffAt_norm ℝ (n := 1) (norm_pos_iff.mp hp)).differentiableAt one_ne_zero
    rw [h.fderiv_eq,map_smul,hd.fderiv_norm_self]
    exact inv_mul_cancel₀ hp.ne'

end DifferentialGeometry.FourManifold
