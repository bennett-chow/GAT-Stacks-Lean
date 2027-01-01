import IndexTheory.Analysis.TwoFormHeatSummability
import IndexTheory.Analysis.MetricHodgeStarL2
import IndexTheory.Analysis.TwoFormHeatSemigroup
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Absolute convergence of the actual star-inserted heat diagonal

The sum uses the actual compact-resolvent Hilbert basis and the completed
geometric Hodge star. No infinite-dimensional algebraic trace is used.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace Topology
open Filter

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem norm_star_heat_diagonal_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 ≤ t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    ‖⟪metricHodgeStarTwoFormL2 g o
      (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
      twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ‖ ≤
      Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) := by
  calc
    _ ≤ ‖metricHodgeStarTwoFormL2 g o
          (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i))‖ *
          ‖twoFormCurvatureShiftedResolventEigenbasis g i‖ := norm_inner_le_norm _ _
    _ = _ := by
      rw [(metricHodgeStarTwoFormL2 g o).norm_map, twoFormHeatSemigroup_apply_basis g o ht,
        norm_smul, (twoFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one, mul_one]
      congr 1
      ring

/-- The actual star-inserted heat diagonal is absolutely summable at every
positive time, with the compact-resolvent basis including multiplicity. -/
theorem summable_twoFormStarHeat_diagonal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ) :=
  Summable.of_norm_bounded (summable_twoFormHeat_weights g o ht)
    (norm_star_heat_diagonal_le g o ht.le)

/-- The absolute value of the convergent star-inserted spectral sum is bounded
by the ordinary positive heat-weight sum. -/
theorem norm_tsum_twoFormStarHeat_diagonal_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    ‖∑' i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ‖ ≤
      ∑' i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)),
        Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) := by
  exact (norm_tsum_le_tsum_norm (summable_twoFormStarHeat_diagonal g o ht).norm).trans
    (Summable.tsum_le_tsum (norm_star_heat_diagonal_le g o ht.le)
      (summable_twoFormStarHeat_diagonal g o ht).norm (summable_twoFormHeat_weights g o ht))

/-- Finite star-inserted spectral sums converge uniformly on every time ray
bounded away from zero. The limit is the same actual spectral sum. -/
theorem tendstoUniformlyOn_twoFormStarHeat_diagonal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {a : ℝ} (ha : 0 < a) :
    let b := twoFormCurvatureShiftedResolventEigenbasis g
    TendstoUniformlyOn
      (fun F : Finset (Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) =>
        fun t : ℝ => ∑ i ∈ F, ⟪metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b i)), b i⟫_ℝ)
      (fun t : ℝ => ∑' i, ⟪metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b i)), b i⟫_ℝ)
      atTop (Set.Ici a) := by
  apply tendstoUniformlyOn_tsum (summable_twoFormHeat_weights g o ha)
  intro i t ht
  exact (norm_star_heat_diagonal_le g o (ha.le.trans ht) i).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht)
      (twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property)))

end IndexTheory.Analysis
