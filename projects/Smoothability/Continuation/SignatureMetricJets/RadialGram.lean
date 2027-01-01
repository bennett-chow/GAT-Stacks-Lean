import Continuation.SignatureMetricJets.CurvatureSymmetry

/-! Actual second, third and fourth metric derivatives of the original radial fields. -/
noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem radial_iterate_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    (((covDerivAlong g (radialCurve g p x))^[0]) (radialJacobiField g p x w) 0 : E) =
      0 := by
  exact radialJacobiField_zero g p x w

private theorem radial_iterate_one
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    (((covDerivAlong g (radialCurve g p x))^[1]) (radialJacobiField g p x w) 0 : E) =
      w := by
  exact covDerivAlong_radialJacobiField_zero g p x w

private theorem radial_iterate_two
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    (((covDerivAlong g (radialCurve g p x))^[2]) (radialJacobiField g p x w) 0 : E) =
      0 := by
  exact radialJacobiField_second_covariant_derivative_eq_zero g p x w

private theorem radial_iterate_three
    (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    (((covDerivAlong g (radialCurve g p x))^[3]) (radialJacobiField g p x w) 0 : E) =
      -Curvature.riemannOp (Connection.LeviCivita g) p w x x := by
  exact radialJacobiField_third_covariant_derivative g p x w

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem metric_neg_left (g : SmoothRiemannianMetric I M) (q : M) (a b : E) :
    g.inner q (-a : E) b = -g.inner q a b := by
  exact congrArg (fun A : E →L[ℝ] ℝ => A b)
    ((g.inner q : E →L[ℝ] E →L[ℝ] ℝ).map_neg a)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem metric_neg_right (g : SmoothRiemannianMetric I M) (q : M) (a b : E) :
    g.inner q a (-b : E) = -g.inner q a b := by
  exact (g.inner q a : E →L[ℝ] ℝ).map_neg b

theorem radialJacobi_inner_second_derivative
    (g : SmoothRiemannianMetric I M) (p : M) (x v w : E) :
    iteratedDeriv 2 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x w t)) 0 =
      2 * g.inner p v w := by
  have h := iteratedDeriv_inner g 2
    ((contMDiffAt_radialJacobiField_zero g p x v).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((contMDiffAt_radialJacobiField_zero g p x w).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hv : (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x v) 0 : E) = v := by
    exact covDerivAlong_radialJacobiField_zero (I := I) g p x v
  have hw : (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : E) = w := by
    exact covDerivAlong_radialJacobiField_zero (I := I) g p x w
  refine h.trans ?_
  norm_num only [Finset.sum_range_succ, radial_iterate_zero, radial_iterate_one,
    radial_iterate_two, radial_iterate_three,
    Function.comp_apply, id_eq, radialCurve_apply, radialJacobiField_zero,
    covDerivAlong_radialJacobiField_zero, hv, hw,
    radialCurve_zero, map_zero, zero_apply, zero_add, add_zero, zero_mul,
    mul_zero, Nat.choose, map_neg, neg_apply, smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
  exact congrArg (fun q : M => (2 : ℝ) * g.inner q v w) (radialCurve_zero g p x)

theorem radialJacobi_inner_third_derivative
    (g : SmoothRiemannianMetric I M) (p : M) (x v w : E) :
    iteratedDeriv 3 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x w t)) 0 =
      0 := by
  have h := iteratedDeriv_inner g 3
    ((contMDiffAt_radialJacobiField_zero g p x v).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3))
    ((contMDiffAt_radialJacobiField_zero g p x w).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3))
  refine h.trans ?_
  norm_num only [Finset.sum_range_succ, radial_iterate_zero, radial_iterate_one,
    radial_iterate_two, radial_iterate_three,
    Function.comp_apply, id_eq, radialCurve_apply, radialJacobiField_zero,
    covDerivAlong_radialJacobiField_zero,
    radialJacobiField_second_covariant_derivative_eq_zero,
    radialCurve_zero, map_zero, zero_apply, zero_add, add_zero, zero_mul,
    mul_zero, Nat.choose, map_neg, neg_apply, smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
  change (1 : ℝ) * 0 + 3 * 0 = 0
  ring

theorem radialJacobi_inner_fourth_derivative
    (g : SmoothRiemannianMetric I M) (p : M) (x v w : E) :
    iteratedDeriv 4 (fun t => g.inner (radialCurve g p x t)
      (radialJacobiField g p x v t) (radialJacobiField g p x w t)) 0 =
      -8 * g.inner p (Curvature.riemannOp (Connection.LeviCivita g) p v x x) w := by
  have h := iteratedDeriv_inner g 4
    ((contMDiffAt_radialJacobiField_zero g p x v).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4))
    ((contMDiffAt_radialJacobiField_zero g p x w).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4))
  have hv : (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x v) 0 : E) = v := by
    exact covDerivAlong_radialJacobiField_zero (I := I) g p x v
  have hw : (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : E) = w := by
    exact covDerivAlong_radialJacobiField_zero (I := I) g p x w
  refine h.trans ?_
  norm_num only [Finset.sum_range_succ, radial_iterate_zero, radial_iterate_one,
    radial_iterate_two, radial_iterate_three,
    Function.comp_apply, id_eq, radialCurve_apply, radialJacobiField_zero,
    covDerivAlong_radialJacobiField_zero, hv, hw,
    radialJacobiField_second_covariant_derivative_eq_zero,
    radialJacobiField_third_covariant_derivative,
    radialCurve_zero, map_zero, zero_apply, zero_add, add_zero, zero_mul,
    mul_zero, Nat.choose, map_neg, neg_apply, smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
  have hmetric := congrArg
    (fun q : M => (4 : ℝ) * -g.inner q v (Curvature.riemannOp (Connection.LeviCivita g) p w x x) +
      4 * -g.inner q (Curvature.riemannOp (Connection.LeviCivita g) p v x x) w)
    (radialCurve_zero g p x)
  have hneg₁ := metric_neg_right g (radialCurve g p x 0) v
    (Curvature.riemannOp (Connection.LeviCivita g) p w x x)
  have hneg₂ := metric_neg_left g (radialCurve g p x 0)
    (Curvature.riemannOp (Connection.LeviCivita g) p v x x) w
  refine (congrArg₂ (fun a b : ℝ => 4 * a + 4 * b) hneg₁ hneg₂).trans (hmetric.trans ?_)
  have hsymm := Curvature.riemannOp_diag_symm g p x v w
  linear_combination 4 * hsymm

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
