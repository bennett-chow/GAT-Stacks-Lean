import DifferentialGeometry.Geometry.Connection.Laplacian.Map
import DifferentialGeometry.Geometry.Connection.HomBundle.Basic

/-! # Parallel endomorphisms and the connection Laplacian -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.HomConnectionGen
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Left composition by a parallel endomorphism commutes with the induced
endomorphism connection Laplacian. -/
theorem rawBundleEndomorphismConnLap_parallel_comp
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [cov.ContMDiffCovariantDerivative ∞]
    (S : ContMDiffSection I (F →L[ℝ] F) ∞ (fun y => V y →L[ℝ] V y))
    (hS : homBundleCovariantDerivativeGen I M F V F V cov cov S = 0)
    (A : ∀ y, V y →L[ℝ] V y)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 2
      (fun y => TotalSpace.mk' (F →L[ℝ] F) y (A y))) (x : M) :
    rawBundleEndomorphismConnLap g cov (fun y => (S y).comp (A y)) x =
      (S x).comp (rawBundleEndomorphismConnLap g cov A x) := by
  let D := homBundleCovariantDerivativeGen I M F V F V cov cov
  let φ : ∀ y, (V y →L[ℝ] V y) →ₗ[ℝ] (V y →L[ℝ] V y) := fun y =>
    { toFun := fun B => (S y).comp B
      map_add' := by intro B C; ext w; simp
      map_smul' := by intro a B; ext w; simp }
  have hm (B : ∀ y, V y →L[ℝ] V y)
      (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) 1
        (fun y => TotalSpace.mk' (F →L[ℝ] F) y (B y)))
      (y : M) (X : TangentSpace I y) :
      D (fun z => φ z (B z)) y X = φ y (D B y X) := by
    change D (fun z => (S z).comp (B z)) y X = (S y).comp (D B y X)
    rw [homBundleCovariantDerivativeGen_comp cov cov cov
      ((hB y).mdifferentiableAt one_ne_zero) (S.contMDiff.mdifferentiable (by simp) y), hS]
    simp [D]
  exact CovariantDerivative.rawBundleConnLap_map D inferInstance D φ hm g A hA x

end DifferentialGeometry.Geometry.Connection
