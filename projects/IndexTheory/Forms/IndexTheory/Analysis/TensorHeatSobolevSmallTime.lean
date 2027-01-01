import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.Smoothing

/-! # Integer-order small-time bounds for the tensor heat semigroup -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The actual tensor heat semigroup has the expected polynomial bound from L² to
any nonnegative even Sobolev order. -/
theorem exists_tensorHeatSemigroup_sobolev_smallTime_bound
    (g : SmoothRiemannianMetric I M) (r s n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ f : TensorL2 r s g,
        ‖DifferentialGeometry.Analysis.Spectral.tensorHeatSemigroupHs g r s
          ((2 * n : ℕ) : ℝ) ht f‖ ≤ (C / t ^ n) * ‖f‖ := by
  refine ⟨Real.sqrt (tensorSmoothingConst ((2 * n : ℕ) : ℝ)), by positivity,
    fun t ht ht1 f => ?_⟩
  let U := (tensorHsZeroEquivL2 (tensorResolventL2_isCompactOperator g r s)).symm f
  have hb := TensorHs.norm_heatHsFun_le_smoothing
    (show (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) by positivity) ht ht1 U
  have hn : ‖U‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _
  have hp : t ^ (-(((2 * n : ℕ) : ℝ) / 2)) = 1 / t ^ n := by
    have he : -(((2 * n : ℕ) : ℝ) / 2) = -(n : ℝ) := by push_cast; ring
    rw [he, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]
  rw [sub_zero, hp, hn] at hb
  have he : DifferentialGeometry.Analysis.Spectral.tensorHeatSemigroupHs g r s
      ((2 * n : ℕ) : ℝ) ht f = TensorHs.heatHsFun ((2 * n : ℕ) : ℝ) ht U := by
    ext i
    rw [DifferentialGeometry.Analysis.Spectral.tensorHeatSemigroupHs_coeff,
      TensorHs.heatHsFun_coeff]
    simp only [U, tensorHsZeroEquivL2_symm_coeff]
  rw [he]
  simpa only [div_eq_mul_inv, one_div, one_mul] using hb

end IndexTheory.Analysis
