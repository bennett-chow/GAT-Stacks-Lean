import RicciFlow.VolumeDichotomy.SectionalEvolutionHodge
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! Actual horizontal Hodge curvature through product charts and scalar scales. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
section GeneralNaturality
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

private theorem hodge_entry_standard (g : SmoothRiemannianMetric I M) (x : M)
    (b : Fin 3 → TangentSpace I x) (i j : Fin 3) :
    pointwiseHorizontalHodgeMatrix g x b i j =
      metricRm04StandardAt g x (b (horizontalHodgePair i).1) (b (horizontalHodgePair i).2)
        (b (horizontalHodgePair j).2) (b (horizontalHodgePair j).1) := by
  rw [metricRm04StandardAt_apply]
  unfold pointwiseHorizontalHodgeMatrix
  rw [metricRm04_apply]
  congr 1
  ext k
  fin_cases k <;> rfl

/-- Curvature coefficients are transported by the actual differential of a
local diffeomorphism, including when the source patch is incomplete. -/
theorem pointwiseHorizontalHodgeMatrix_localPullMetric
    (g : SmoothRiemannianMetric J N) (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ)
    (x : M) (b : Fin 3 → TangentSpace I x) :
    pointwiseHorizontalHodgeMatrix (localPullMetric g φ hφ) x b =
      pointwiseHorizontalHodgeMatrix g (φ x) (fun i => mfderiv I J φ x (b i)) := by
  ext i j
  simp only [hodge_entry_standard, metricRm04StandardAt_localPullMetric]


end GeneralNaturality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- Genuine product curvature evaluated on four horizontal vectors is the
factor curvature. The product uses its native normed model. -/
theorem sectionalRm_product_horizontal [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M) (y : N) (a b c d : TangentSpace I x) :
    metricRm04StandardAt (g.prod h) (x, y)
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) =
        metricRm04StandardAt g x a b c d := by
  rw [metricRm04StandardAt_apply, metricRm04At_productMetric_apply]
  have hfirst : (fun k : Fin 4 => (vec4 (I := I.prod J) (x := (x, y))
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) k).1) = vec4 (I := I) (x := x) a b c d := by
    ext k
    fin_cases k <;> rfl
  have hsecond : (fun k : Fin 4 => (vec4 (I := I.prod J) (x := (x, y))
      (a, (0 : TangentSpace J y)) (b, 0) (c, 0) (d, 0) k).2) = 0 := by
    ext k
    fin_cases k <;> rfl
  rw [hfirst, hsecond]
  have hz : metricRm04At h y (0 : Fin 4 → TangentSpace J y) = 0 :=
    (metricRm04At h y).map_coord_zero (0 : Fin 4) rfl
  rw [hz, add_zero]
  rfl

/-- The actual cyclic horizontal Hodge matrix in a genuine product is the
factor matrix; the second factor need not be flat. -/
theorem pointwiseHorizontalHodgeMatrix_product_horizontal
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (x : M) (y : N) (b : Fin 3 → TangentSpace I x) :
    pointwiseHorizontalHodgeMatrix (g.prod h) (x,y)
      (fun i => (b i, (0 : TangentSpace J y))) = pointwiseHorizontalHodgeMatrix g x b := by
  ext i j
  rw [hodge_entry_standard, hodge_entry_standard]
  exact sectionalRm_product_horizontal g h _ _ _ _ _ _

section ProductChart
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {LH : Type*} [TopologicalSpace LH] {K₀ : ModelWithCorners ℝ L LH}
  {P : Type*} [TopologicalSpace P] [ChartedSpace LH P] [IsManifold K₀ ∞ P] [T2Space P]

/-- Horizontal curvature in an actual local product chart equals factor
curvature. Only the differential's values on the given three vectors are supplied. -/
theorem pointwiseHorizontalHodgeMatrix_localPull_product_horizontal
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (φ : P → M × N) (hφ : IsLocalDiffeomorph K₀ (I.prod J) ∞ φ)
    (p : P) (b : Fin 3 → TangentSpace K₀ p)
    (c : Fin 3 → TangentSpace I (φ p).1)
    (hpush : ∀ i, mfderiv K₀ (I.prod J) φ p (b i) = (c i, (0 : TangentSpace J (φ p).2))) :
    pointwiseHorizontalHodgeMatrix (localPullMetric (g.prod h) φ hφ) p b =
      pointwiseHorizontalHodgeMatrix g (φ p).1 c := by
  ext i j
  rw [hodge_entry_standard, hodge_entry_standard, metricRm04StandardAt_localPullMetric]
  rw [hpush, hpush, hpush, hpush]
  exact sectionalRm_product_horizontal g h _ _ _ _ _ _

/-- The same actual chart identification at the intrinsic minimum level. -/
theorem minimumRayleigh_localPull_product_horizontal
    [I.Boundaryless] [J.Boundaryless]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (φ : P → M × N) (hφ : IsLocalDiffeomorph K₀ (I.prod J) ∞ φ)
    (p : P) (b : Fin 3 → TangentSpace K₀ p)
    (C : Module.Basis (Fin 3) ℝ (TangentSpace I (φ p).1))
    (hC : OrthonormalBasisAt g (φ p).1 C)
    (hpush : ∀ i, mfderiv K₀ (I.prod J) φ p (b i) = (C i, (0 : TangentSpace J (φ p).2))) :
    minimumRayleighQuotient3
      (pointwiseHorizontalHodgeMatrix (localPullMetric (g.prod h) φ hφ) p b) =
        leastCurvatureOperatorEigenvalueAt g (φ p).1
          (metricAlgebraicCurvatureTensorAt g (φ p).1) := by
  rw [pointwiseHorizontalHodgeMatrix_localPull_product_horizontal g h φ hφ p b C hpush]
  exact minimumRayleigh_pointwiseHorizontalHodgeMatrix g (φ p).1 C hC

end ProductChart

/-- The least Hodge Rayleigh value rescales intrinsically, irrespective of
which orthonormal bases are chosen before and after scalar rescaling. -/
theorem minimumRayleigh_pointwiseHorizontalHodgeMatrix_scale
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M)
    (B C : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hB : OrthonormalBasisAt g x B) (hC : OrthonormalBasisAt (scaleMetric c hc g) x C) :
    minimumRayleighQuotient3 (pointwiseHorizontalHodgeMatrix (scaleMetric c hc g) x C) =
      minimumRayleighQuotient3 (pointwiseHorizontalHodgeMatrix g x B) / c := by
  rw [minimumRayleigh_pointwiseHorizontalHodgeMatrix _ _ _ hC,
    minimumRayleigh_pointwiseHorizontalHodgeMatrix _ _ _ hB,
    leastCurvatureOperatorEigenvalueAt_scaleMetric]

end RicciFlow.VolumeDichotomy
