import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.RowJacobian
import RicciFlow.Analysis.Integration.Measure.EuclideanParamDensity
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.OriginalBall

/-! The sharp pointwise Jacobian comparison in an arbitrary source parameterization. -/

noncomputable section
open Manifold Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator Geometry.Connection Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M]
private local instance : MeasurableSpace (Euc n) := borel _
private local instance : BorelSpace (Euc n) := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The absolute Euclidean Jacobian of a dimension-matched coordinate tuple
in a source parameterization is bounded by the parameter volume density times
the product bound for its individual gradient norms. -/
theorem abs_det_fderiv_tuple_comp_le_paramDensity
    (g : SmoothRiemannianMetric (𝓡 n) M) (F : M → Euc n) (ψ : Euc n → M) (z : Euc n)
    (hψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ z)
    (hF : MDifferentiableAt (𝓡 n) (𝓡 n) F (ψ z)) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ i : Fin n, Real.sqrt (normGradSqFun g (fun x => F x i) (ψ z)) ≤ K) :
    |(fderiv ℝ (F ∘ ψ) z).det| ≤ K ^ n *
      ((Measure.addHaarScalarFactor (modelHaar (E := Euc n)) volume : ℝ) * paramDensity g ψ z) := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let V := TangentSpace (𝓡 n) (ψ z)
  let A : V →ₗ[ℝ] (Euc n) := (mfderiv (𝓡 n) (𝓡 n) F (ψ z)).toLinearMap
  let B : (Euc n) →ₗ[ℝ] V := (mfderiv (𝓡 n) (𝓡 n) ψ z).toLinearMap
  have hfin : Module.finrank ℝ V = n := by
    exact (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 n) (ψ z)).toLinearEquiv.finrank_eq.trans
      finrank_euclideanSpace_fin
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hfin)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hA : A.normDet ≤ K ^ n := by
    apply A.normDet_le_pow_of_coordinate_bound b hK
    intro i v
    let P := (EuclideanSpace.proj i : (Euc n) →L[ℝ] ℝ)
    have hp := DFunLike.congr_fun (P.hasMFDerivAt.comp (ψ z) hF.hasMFDerivAt).mfderiv v
    have hinner : g.inner (ψ z) (gradFun g (fun x => F x i) (ψ z)) v = A v i :=
      (gradFun_metricDual g (fun x => F x i) (ψ z) v).trans hp
    rw [← hinner]
    have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g (ψ z)
      (gradFun g (fun x => F x i) (ψ z)) v
    have hn : Real.sqrt (g.inner (ψ z) v v) = ‖v‖ := by
      change Real.sqrt (inner ℝ v v) = ‖v‖
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hn] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hgrad i) (norm_nonneg _))
  have hB : B.normDet = (Measure.addHaarScalarFactor (modelHaar (E := Euc n)) volume : ℝ) *
      paramDensity g ψ z := by
    rw [modelHaarScalarFactor_mul_paramDensity g ψ z e]
    have hs : B.normDet ^ 2 = (Matrix.gram ℝ (fun i => B (e i))).det :=
      B.normDet_sq_eq_det_gram e
    have he := congrArg Real.sqrt hs
    rw [Real.sqrt_sq B.normDet_nonneg] at he
    exact he
  have hAB : (fderiv ℝ (F ∘ ψ) z).toLinearMap = A.comp B := by
    apply LinearMap.ext
    intro v
    have he := DFunLike.congr_fun (mfderiv_comp z hF hψ) v
    rw [mfderiv_eq_fderiv] at he
    exact he
  rw [← LinearMap.normDet_eq_abs_det, hAB, LinearMap.normDet_comp_of_finrank_eq B A
    (finrank_euclideanSpace_fin.trans hfin.symm), ← hB]
  exact mul_le_mul_of_nonneg_right hA B.normDet_nonneg

end DifferentialGeometry
