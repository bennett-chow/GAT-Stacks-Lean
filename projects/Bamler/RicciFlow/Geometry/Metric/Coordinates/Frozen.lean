/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ChartDistanceComparison
import Mathlib.Analysis.InnerProductSpace.PiL2
import RicciFlow.Analysis.Manifold.Coarea.ChartDensity
import RicciFlow.Analysis.Manifold.Coarea.JacobianDensity

/-! # Exact Euclidean coordinates for the metric frozen at a chart center -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry Set
open scoped ContDiff Manifold
namespace RicciFlow.Geometry.Metric.Coordinates
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual metric frozen at the chart center is Euclidean after one
invertible linear coordinate change. The same actual inverse chart frame is
used in both slots; no arbitrary comparison form replaces the metric. -/
theorem exists_frozen_chart_linear_isometry (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ v w, inner ℝ (A v) (A w) = g.inner p
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let T := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p
  have hp : p ∈ T.baseSet := by
    exact mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p
  let S := (T.continuousLinearEquivAt ℝ p hp).symm
  have hdim : Module.finrank ℝ (TangentSpace I p) = n := by
    rw [← S.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  let b := (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)
  refine ⟨S.trans b.repr.toContinuousLinearEquiv, ?_⟩
  intro v w
  change inner ℝ (b.repr (S v)) (b.repr (S w)) = _
  rw [b.repr.inner_map_map]
  change g.inner p (S v) (S w) = _
  simp only [S, Trivialization.symm_continuousLinearEquivAt_eq]
  rfl

/-- The same frozen-coordinate isometry gives the exact pointwise metric norm. -/
theorem norm_frozen_chart (g : SmoothRiemannianMetric I M) (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v w, inner ℝ (A v) (A w) = g.inner p
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p w))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A v‖ = Real.sqrt (g.inner p
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)) := by
  rw [norm_eq_sqrt_real_inner, hA]

/-- Its absolute determinant is exactly the actual Euclidean-normalized chart
volume density at the center, so distance and volume use the same linear map. -/
theorem abs_det_frozen_chart (g : SmoothRiemannianMetric I M) (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v w, inner ℝ (A v) (A w) = g.inner p
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p w)) :
    |A.toLinearEquiv.toLinearMap.det| =
      RicciFlow.Analysis.Manifold.Coarea.euclideanChartDensity g p p := by
  let B := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toBilinForm
  have hB (v w : EuclideanSpace ℝ (Fin n)) : B v w = inner ℝ v w := by
    simp only [B, ContinuousLinearMap.toBilinForm_apply]
    exact _root_.innerSL_apply_apply ℝ v w
  have hbase : (Matrix.of fun i j : Fin n =>
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, hB, ← EuclideanSpace.basisFun_apply,
      OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
  have h := RicciFlow.Analysis.Manifold.Coarea.sqrt_gram_linearMap B A.toLinearEquiv.toLinearMap
  rw [hbase, Matrix.det_one, Real.sqrt_one, mul_one] at h
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, hB, hA] at h
  exact h.symm

/-- The pinned actual Riemannian distance comparison expressed in the same
frozen Euclidean coordinates. The linear map is fixed independently of K. -/
theorem exists_open_frozen_chart_comparison [RegularSpace M]
    (g : SmoothRiemannianMetric I M) (p : M)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v w, inner ℝ (A v) (A w) = g.inner p
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p v)
      ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) p).symmL ℝ p w))
    {K : ℝ} (hK : 1 < K) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ (U : Set M) ⊆ (chartAt H p).source ∧
      ∀ x ∈ U, ∀ y ∈ U,
        ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖ ≤
          ENNReal.ofReal K * riemannianEDistOf g x y ∧
        riemannianEDistOf g x y ≤
          ENNReal.ofReal K * ENNReal.ofReal ‖A (extChartAt I p y - extChartAt I p x)‖ := by
  obtain ⟨U, hp, hU, hdist⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_open_riemannianEDistOf_comparison g p hK
  refine ⟨U, hp, hU, ?_⟩
  intro x hx y hy
  simpa only [norm_frozen_chart g p A hA] using hdist x hx y hy

end RicciFlow.Geometry.Metric.Coordinates
