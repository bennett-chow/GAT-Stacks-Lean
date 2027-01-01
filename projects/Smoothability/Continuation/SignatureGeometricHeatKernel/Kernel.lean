import Continuation.SignatureGeometricHeatKernel.Evaluation
import Continuation.SignatureCurvatureOperator.ExteriorMetric

/-! The native positive-time two-form heat kernel from evaluation and its metric adjoint. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjoint of heat evaluation for the actual tensor fiber metric and
its matching completed tensor L² inner product. -/
def twoFormHeatEvaluationAdjoint (t : ℝ) (ht : 0 < t) (x : M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  let X := (tensorL2AlternatingProjection g 2).range
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let A : X →L[ℝ] F := twoFormHeatEvaluation g o t ht x
  let B : F →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun v := ((twoFormMetricData g x).innerCLM v).comp A
      map_add' v w := by
        ext f
        change (twoFormMetricData g x).inner (v + w) (A f) =
          (twoFormMetricData g x).inner v (A f) + (twoFormMetricData g x).inner w (A f)
        simp only [MetricFiberData.inner, map_add]
        rfl
      map_smul' c v := by
        ext f
        change (twoFormMetricData g x).inner (c • v) (A f) =
          c * (twoFormMetricData g x).inner v (A f)
        simp only [MetricFiberData.inner, map_smul]
        rfl }
  ((InnerProductSpace.toDual ℝ X).symm.toLinearEquiv.toLinearMap.comp B).toContinuousLinearMap

/-- The defining adjoint identity uses the actual metric at the evaluated point. -/
theorem twoFormHeatEvaluationAdjoint_inner (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ⟪twoFormHeatEvaluationAdjoint g o t ht x v, f⟫_ℝ =
      (twoFormMetricData g x).inner v (twoFormHeatEvaluation g o t ht x f) := by
  unfold twoFormHeatEvaluationAdjoint
  change ⟪(InnerProductSpace.toDual ℝ (tensorL2AlternatingProjection g 2).range).symm
    (((twoFormMetricData g x).innerCLM v).comp (twoFormHeatEvaluation g o t ht x)), f⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The heat kernel acts between the actual two-form fibers. The adjoint and
L² space both use the tensor metric, twice the exterior metric. -/
def twoFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M) :
    (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (twoFormHeatEvaluation g o (t / 2) (half_pos ht) x).comp
    (twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y)

/-- Pairing the heat kernel is the Hilbert pairing of its two evaluation adjoints. -/
theorem twoFormHeatKernel_inner (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y v) w =
      ⟪twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y v,
        twoFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) x w⟫_ℝ := by
  rw [(twoFormMetricData g x).inner_comm, real_inner_comm,
    twoFormHeatEvaluationAdjoint_inner]
  rfl

/-- Swapping the two points gives the fiber-metric adjoint of the heat kernel. -/
theorem twoFormHeatKernel_adjoint (t : ℝ) (ht : 0 < t) (x y : M) :
    MetricFiberData.adjoint (twoFormMetricData g y) (twoFormMetricData g x)
      (twoFormHeatKernel g o t ht x y).toLinearMap =
        (twoFormHeatKernel g o t ht y x).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (twoFormMetricData g y).flat.injective
  ext v
  change (twoFormMetricData g y).inner _ v = (twoFormMetricData g y).inner _ v
  rw [MetricFiberData.adjoint_inner, (twoFormMetricData g x).inner_comm]
  change (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x y v) w =
    (twoFormMetricData g y).inner (twoFormHeatKernel g o t ht y x w) v
  rw [twoFormHeatKernel_inner, twoFormHeatKernel_inner, real_inner_comm]

/-- The diagonal heat kernel is positive for the actual fiber metric. -/
theorem twoFormHeatKernel_inner_self_nonneg (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    0 ≤ (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht x x v) v := by
  rw [twoFormHeatKernel_inner]
  exact real_inner_self_nonneg

end IndexTheory.Analysis
