/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarJacobianBounds
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Squared error of the actual two-coordinate spatial Jacobian -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea

private theorem sqrt_psd_two_error_sq_le {a b c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hdet : 0 ≤ a * c - b ^ 2) :
    (Real.sqrt (a * c - b ^ 2) - 1) ^ 2 ≤
      3 * ((a - 1) ^ 2 + (c - 1) ^ 2 + b ^ 2) := by
  let d := Real.sqrt (a * c - b ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hdsq : d ^ 2 = a * c - b ^ 2 := Real.sq_sqrt hdet
  have hupper : d ≤ (a + c) / 2 := by
    apply (sq_le_sq₀ hd (by positivity)).mp
    nlinarith only [hdsq, sq_nonneg (a - c), sq_nonneg b]
  have hlower : min a c - |b| ≤ d := by
    by_cases hac : a ≤ c
    · rw [min_eq_left hac]
      by_cases hab : a ≤ |b|
      · linarith only [hd, hab]
      · have hba : |b| ≤ a := (lt_of_not_ge hab).le
        have hprod := mul_le_mul_of_nonneg_left hac ha
        have hcross := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg b)
          (sub_nonpos.mpr hba)
        apply (sq_le_sq₀ (sub_nonneg.mpr hba) hd).mp
        nlinarith only [hprod, hcross, hdsq, sq_abs b]
    · have hca : c ≤ a := (lt_of_not_ge hac).le
      rw [min_eq_right hca]
      by_cases hcb : c ≤ |b|
      · linarith only [hd, hcb]
      · have hbc : |b| ≤ c := (lt_of_not_ge hcb).le
        have hprod := mul_le_mul_of_nonneg_left hca hc
        have hcross := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg b)
          (sub_nonpos.mpr hbc)
        apply (sq_le_sq₀ (sub_nonneg.mpr hbc) hd).mp
        nlinarith only [hprod, hcross, hdsq, sq_abs b]
  let e := |a - 1| + |c - 1| + |b|
  have he0 : 0 ≤ e := by dsimp only [e]; positivity
  have he : |d - 1| ≤ e := by
    apply abs_le.mpr
    constructor
    · by_cases hac : a ≤ c
      · rw [min_eq_left hac] at hlower
        dsimp only [e]
        linarith only [hlower, neg_le_abs (a - 1), abs_nonneg (c - 1)]
      · rw [min_eq_right (lt_of_not_ge hac).le] at hlower
        dsimp only [e]
        linarith only [hlower, neg_le_abs (c - 1), abs_nonneg (a - 1)]
    · dsimp only [e]
      linarith only [hupper, le_abs_self (a - 1), le_abs_self (c - 1),
        abs_nonneg (a - 1), abs_nonneg (c - 1), abs_nonneg b]
  have hsquared := (sq_le_sq₀ (abs_nonneg (d - 1)) he0).mpr he
  rw [sq_abs] at hsquared
  have hsum : e ^ 2 ≤ 3 * ((a - 1) ^ 2 + (c - 1) ^ 2 + b ^ 2) := by
    dsimp only [e]
    nlinarith only [sq_nonneg (|a - 1| - |c - 1|), sq_nonneg (|a - 1| - |b|),
      sq_nonneg (|c - 1| - |b|), sq_abs (a - 1), sq_abs (c - 1), sq_abs b]
  exact hsquared.trans hsum

section Vectors
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The determinant error for any actual pair of tangent vectors. No
independence, nonvanishing, or positive determinant assumption is needed. -/
theorem sqrt_two_gradient_gram_error_sq_le
    (g : SmoothRiemannianMetric I M) (x : M) (U V : TangentSpace I x) :
    (Real.sqrt (g.inner x U U * g.inner x V V - g.inner x U V ^ 2) - 1) ^ 2 ≤
      3 * ((g.inner x U U - 1) ^ 2 + (g.inner x V V - 1) ^ 2 + g.inner x U V ^ 2) :=
  sqrt_psd_two_error_sq_le (metric_inner_self_nonneg g x U) (metric_inner_self_nonneg g x V)
    (sub_nonneg.mpr (SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x U V))
end Vectors

section ActualCoordinates
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- The canonical coarea Jacobian of the actual two scalar coordinates has
its squared error bounded by their three actual Gram-square errors. -/
theorem sqrt_spatialTwoScalarGram_error_sq_le
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    (Real.sqrt (spatialTwoScalarGram g f h x).det - 1) ^ 2 ≤
      3 * ((normGradSqFun g f x - 1) ^ 2 + (normGradSqFun g h x - 1) ^ 2 +
        g.inner x (gradientFun g f x) (gradientFun g h x) ^ 2) := by
  have hh := sqrt_two_gradient_gram_error_sq_le g x (gradientFun g f x) (gradientFun g h x)
  simpa only [spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, normGradSqFun,
      DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun,
    g.symm x (gradFun g h x) (gradFun g f x), pow_two] using hh

end ActualCoordinates
end RicciFlow.Analysis.Manifold.Coarea
