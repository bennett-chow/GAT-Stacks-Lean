import IndexTheory.Analysis.TwoFormHeatSmoothInputBound
import IndexTheory.Analysis.TwoFormHeatSmoothing

/-! # Strong Sobolev initial convergence of the actual two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private theorem smooth_initial_resolvent_lift (n : ℕ) (α : DifferentialForm I M 2) :
    twoFormCurvatureShiftedResolventPowerHs g n
      (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)) =
      ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α) := by
  apply tensorHsToL2_injective (by positivity)
  rw [twoFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs,
    twoFormCurvatureShiftedResolvent_pow_smoothForm]
  rfl

private theorem smooth_heat_resolvent_lift (n : ℕ) (α : DifferentialForm I M 2)
    (t : ℝ) (ht : 0 < t) :
    twoFormCurvatureShiftedResolventPowerHs g n
      (twoFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α))) =
      ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
        (smoothFormToTensor g
          (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α))) := by
  apply tensorHsToL2_injective (by positivity)
  rw [twoFormCurvatureShiftedResolventPowerHs_toL2, tensorHsToL2_ccTensorToHs]
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacianTwoForm g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  have hcomm := (twoFormHeatSemigroup_commute_resolvent g o ht.le).symm.pow_left n
  have he := congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range => L z) hcomm.eq
  change (twoFormCurvatureShiftedResolvent g ^ n) (twoFormHeatSemigroup g o t z) =
    twoFormHeatSemigroup g o t ((twoFormCurvatureShiftedResolvent g ^ n) z) at he
  rw [twoFormCurvatureShiftedResolvent_pow_smoothForm] at he
  exact (congrArg Subtype.val he).trans
    (congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht
      (smoothFormToAlternatingL2 g 2 α))).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat flow from a smooth two-form converges to that same form in every
nonnegative even Sobolev order as positive time tends to zero. The extension at
nonpositive times is the initial form and does not change the one-sided limit. -/
theorem tendsto_smoothTwoFormHeatSemigroup_toHs_zero (n : ℕ)
    (α : DifferentialForm I M 2) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    Filter.Tendsto (fun t : ℝ => if ht : 0 < t then
        ccTensorToHs g 2 ((2 * n : ℕ) : ℝ)
          (smoothFormToTensor g
            (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α)))
      else ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (ccTensorToHs g 2 ((2 * n : ℕ) : ℝ) (smoothFormToTensor g α))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacianTwoForm g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  have hS : Filter.Tendsto (fun t => twoFormHeatSemigroup g o t z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
    have h := ((twoFormHeatSemigroup g o).continuousOn_apply z 0 (by simp)).tendsto
    rw [(twoFormHeatSemigroup g o).apply_zero] at h
    exact h.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have hA := ((twoFormCurvatureShiftedResolventPowerHs g n).continuous.tendsto z).comp hS
  rw [smooth_initial_resolvent_lift g o n α] at hA
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [dite_eq_left ht']
  exact smooth_heat_resolvent_lift g o n α t ht'

end IndexTheory.Analysis
