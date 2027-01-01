import IndexTheory.Geometry.MetricCurvatureCoordinates4
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature

/-! # Four-dimensional Euler density at constant sectional curvature

The round-sphere specialization uses the existing canonical round metric and
its proved curvature formula. The coefficient follows from the geometric
Pfaffian bridge, rather than from a scalar called curvature supplied by hand.
-/

noncomputable section

open Bundle Module Metric
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace IndexTheory

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The geometric Euler density at a point of constant sectional curvature κ. -/
theorem metricEulerDensity4_of_constant_sectional_curvature
    (g : SmoothRiemannianMetric (𝓡 4) M) (x : M) (κ : ℝ)
    (hsec : ∀ X Y : TangentSpace (𝓡 4) x,
      metricRm04StandardAt g x X Y Y X =
        κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    metricEulerDensity4 g x = 3 * κ ^ 2 / (4 * Real.pi ^ 2) := by
  let : RiemannianBundle (TangentSpace (𝓡 4) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)).reindex
    (finCongr (show finrank ℝ (TangentSpace (𝓡 4) x) = 4 by
      change finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4
      simp))
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    exact b.inner_eq_ite i j
  rw [MetricCurvature4.metricEulerDensity4_eq_pfaffianCoefficient g x b.toBasis hb]
  have ht (i j k l : Fin 4) : MetricCurvature4.frameTensor g x b.toBasis i j k l =
      κ * ((if l = j then 1 else 0) * (if k = i then 1 else 0) -
        (if k = j then 1 else 0) * (if l = i then 1 else 0)) := by
    have hh := metricRm_of_sec g x κ hsec (b k) (b l) (b j) (b i)
    simpa only [MetricCurvature4.frameTensor, metricRm04StandardAt,
      tensor04StandardAt_apply, OrthonormalBasis.coe_toBasis, hb] using hh
  congr 1
  simp only [CurvatureCoordinates4.pfaffianCoefficient, MetricCurvature4.coefficients,
    CurvatureCoordinates4.ofTensor, CurvatureCoordinates4.wedgeTop,
    CurvatureCoordinates4.matrix]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [ht]
  norm_num
  ring

private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩

/-- Canonical unit round four-sphere: the Euler scalar density is 3/(4π²). -/
theorem metricEulerDensity4_roundSphere
    (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    metricEulerDensity4 (roundMetric (E := EuclideanSpace ℝ (Fin 5)) (n := 4)) x =
      3 / (4 * Real.pi ^ 2) := by
  have h := metricEulerDensity4_of_constant_sectional_curvature
    (roundMetric (E := EuclideanSpace ℝ (Fin 5)) (n := 4)) x 1
    (fun X Y => by simpa only [one_mul] using roundMetric_sec_value x X Y)
  simpa only [one_pow, mul_one] using h

/-- The pointwise flat case, for the actual canonical curvature tensor. -/
theorem metricEulerDensity4_eq_zero_of_flat
    (g : SmoothRiemannianMetric (𝓡 4) M) (x : M)
    (hflat : metricRm04At g x = 0) : metricEulerDensity4 g x = 0 := by
  have h := metricEulerDensity4_of_constant_sectional_curvature g x 0
    (fun X Y => by simp [metricRm04StandardAt, hflat, tensor04StandardAt_apply])
  simpa using h

end IndexTheory
