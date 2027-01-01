import Continuation.DiracNormalDensity.ParametricDensity
import Continuation.DiracParametricVolume.ChartDerivative
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The unchanged parametric Gram determinant is the actual coordinate Jacobian density. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Matrix
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem paramGramMatrix_eq_mul
    (g : SmoothRiemannianMetric I M)
    (f : E → M) {x : E} (hf : MDifferentiableAt (modelWithCornersSelf ℝ E) I f x)
    (y₀ : M) (hy : f x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet) :
    paramGramMatrix (I := I) g f x =
      (LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E)
        (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap)ᵀ *
      chartGramMatrix g y₀ (f x) *
      LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E)
        (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap := by
  let J : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E)
      (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).toLinearMap
  have hmul :
      (Matrix.of fun i j =>
          g.inner (f x)
            (mfderiv (modelWithCornersSelf ℝ E) I f x ((chartModelBasis E) i))
            (mfderiv (modelWithCornersSelf ℝ E) I f x ((chartModelBasis E) j))) =
        Jᵀ * chartGramMatrix g y₀ (f x) * J := by
    ext i j
    have hsum :
        g.inner (f x)
            (mfderiv (modelWithCornersSelf ℝ E) I f x ((chartModelBasis E) i))
            (mfderiv (modelWithCornersSelf ℝ E) I f x ((chartModelBasis E) j)) =
          ∑ k, ∑ l, J k i * J l j * chartGramMatrix g y₀ (f x) k l := by
      rw [mfderiv_chartModelBasis_eq_sum (I := I) f hf y₀ hy i,
        mfderiv_chartModelBasis_eq_sum (I := I) f hf y₀ hy j]
      have hL :
          g.inner (f x)
              (∑ k, J k i • chartBasisVecFiber (I := I) y₀ k (f x)) =
            ∑ k, J k i •
              g.inner (f x) (chartBasisVecFiber (I := I) y₀ k (f x)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [map_smul]
      rw [hL, sum_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [smul_apply]
      have hR :
          g.inner (f x) (chartBasisVecFiber (I := I) y₀ k (f x))
              (∑ l, J l j • chartBasisVecFiber (I := I) y₀ l (f x)) =
            ∑ l, J l j *
              g.inner (f x) (chartBasisVecFiber (I := I) y₀ k (f x))
                (chartBasisVecFiber (I := I) y₀ l (f x)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [map_smul, smul_eq_mul]
      rw [hR, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      simp only [chartGramMatrix, Matrix.of_apply]
      ring
    rw [Matrix.of_apply, hsum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  exact hmul

theorem paramGramMatrix_det_eq_sq_det_mul
    (g : SmoothRiemannianMetric I M)
    (f : E → M) {x : E} (hf : MDifferentiableAt (modelWithCornersSelf ℝ E) I f x)
    (y₀ : M) (hy : f x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet) :
    (paramGramMatrix (I := I) g f x).det =
      (fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).det ^ 2 *
        (chartGramMatrix g y₀ (f x)).det := by
  rw [paramGramMatrix_eq_mul (I := I) g f hf y₀ hy,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  ring

theorem paramDensity_eq_abs_det_mul_chartDensity_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M)
    (f : E → M) {x : E} (hf : MDifferentiableAt (modelWithCornersSelf ℝ E) I f x)
    (y₀ : M) (hy : f x ∈ (trivializationAt E (TangentSpace I) y₀).baseSet) :
    paramDensity (I := I) g f x =
      |(fderiv ℝ (fun z : E => extChartAt I y₀ (f z)) x).det| *
        chartDensity g y₀ (f x) := by
  rw [paramDensity, paramGramMatrix_det_eq_sq_det_mul (I := I) g f hf y₀ hy]
  unfold chartDensity
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end DifferentialGeometry.Integral.Measure
