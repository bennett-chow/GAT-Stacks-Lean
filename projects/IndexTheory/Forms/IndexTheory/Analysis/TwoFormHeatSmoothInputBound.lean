import IndexTheory.Analysis.TwoFormResolventSobolevPowers
import IndexTheory.Analysis.TwoFormHeatSemigroupEigenforms

/-! # Uniform Sobolev control of heat flow from smooth initial forms -/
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

/-- Powers of the actual resolvent invert the corresponding shifted Hodge
operator powers on every smooth form. -/
theorem twoFormCurvatureShiftedResolvent_pow_smoothForm (n : ℕ) (α : DifferentialForm I M 2) :
    (twoFormCurvatureShiftedResolvent g ^ n)
      (smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)) =
      smoothFormToAlternatingL2 g 2 α := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ']
    change (twoFormCurvatureShiftedResolvent g ^ n)
      (twoFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 2
          (metricHodgeLaplacianTwoForm g o
              (((metricHodgeLaplacianTwoForm g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α) +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (((metricHodgeLaplacianTwoForm g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)))) = _
    rw [twoFormCurvatureShiftedResolvent_smoothForm]
    exact ih

/-- Every even Sobolev norm of heat flow from a smooth form is uniformly
bounded for all nonnegative times by a fixed shifted Hodge derivative of
that same initial form. There is no singular factor at time zero. -/
theorem exists_twoFormHeatSemigroup_smoothInput_sobolev_bound (n : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ α : DifferentialForm I M 2,
      ∃ u : TensorHs g 0 2 ((2 * n : ℕ) : ℝ),
        tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
          (by positivity : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ)) u =
          (twoFormHeatSemigroup g o t (smoothFormToAlternatingL2 g 2 α) : TensorL2 0 2 g) ∧
        ‖u‖ ≤ C * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let A := twoFormCurvatureShiftedResolventPowerHs g n
  refine ⟨‖A‖, A.opNorm_nonneg, fun t ht α => ?_⟩
  let z := smoothFormToAlternatingL2 g 2
    (((metricHodgeLaplacianTwoForm g o +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ n) α)
  refine ⟨A (twoFormHeatSemigroup g o t z), ?_, ?_⟩
  · rw [twoFormCurvatureShiftedResolventPowerHs_toL2]
    have hcomm := (twoFormHeatSemigroup_commute_resolvent g o ht).symm.pow_left n
    have he := congrArg (fun L : (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range => L z) hcomm.eq
    change (twoFormCurvatureShiftedResolvent g ^ n) (twoFormHeatSemigroup g o t z) =
      twoFormHeatSemigroup g o t ((twoFormCurvatureShiftedResolvent g ^ n) z) at he
    rw [he, twoFormCurvatureShiftedResolvent_pow_smoothForm]
  · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((twoFormHeatSemigroup g o).norm_apply_le ht z) A.opNorm_nonneg)

end IndexTheory.Analysis
