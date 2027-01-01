import Continuation.SignatureRoughLaplacian.TraceRegularity
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates

def metricTraceFirstTwoField {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) s
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s p :=
    fun p : M => metricTraceFirstTwo0STensor (I := I) g (A p)
  refine ⟨F, ?_⟩
  exact fun x => contMDiffAt_metricTraceFirstTwo0STensor g A (A.contMDiff x)

@[simp] theorem metricTraceFirstTwoField_apply {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (x : M) :
    metricTraceFirstTwoField (I := I) (M := M) g A x =
      metricTraceFirstTwo0STensor (I := I) g (A x) := by
  unfold metricTraceFirstTwoField
  rfl

theorem metricTraceFirstTwoField_eq_sum {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2))
    (x : M) (tail : Fin s -> TangentSpace I x) :
    Tensor0SSpace.eval
        (metricTraceFirstTwoField (I := I) (M := M) g A x) tail =
      metricTrace0S2InBasis (I := I)
        (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x)
        (fun k l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
            (I := I) g x k l (extChartAt I x x))
        (A x) tail := by
  have hfield := metricTraceFirstTwoField_apply (I := I) (M := M) g A x
  rw [hfield]
  change metricTraceFirstTwo0STensor (I := I) g (A x) tail = _
  rw [metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g
      (DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x)
      (fun k l : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
        DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
          (I := I) g x k l (extChartAt I x x))
      (inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g x)
      (A x) tail]

theorem metricTraceFirstTwoField_add {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    metricTraceFirstTwoField (I := I) (M := M) g (A + B)
      = metricTraceFirstTwoField (I := I) (M := M) g A
        + metricTraceFirstTwoField (I := I) (M := M) g B := by
  classical
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
  refine DFunLike.ext _ _ fun x => ?_
  refine tensor0SSpace_ext (I := I) s x fun tail => ?_
  change Tensor0SSpace.eval
      (metricTraceFirstTwoField (I := I) (M := M) g (A + B) x) tail =
    Tensor0SSpace.eval
      ((metricTraceFirstTwoField (I := I) (M := M) g A
        + metricTraceFirstTwoField (I := I) (M := M) g B) x) tail
  have hsplit :
      Tensor0SSpace.eval
          ((metricTraceFirstTwoField (I := I) (M := M) g A
            + metricTraceFirstTwoField (I := I) (M := M) g B) x) tail
        = Tensor0SSpace.eval (metricTraceFirstTwoField (I := I) (M := M) g A x) tail
          + Tensor0SSpace.eval
            (metricTraceFirstTwoField (I := I) (M := M) g B x) tail := rfl
  rw [hsplit, metricTraceFirstTwoField_eq_sum, metricTraceFirstTwoField_eq_sum,
    metricTraceFirstTwoField_eq_sum]
  have hAB : (A + B) x = A x + B x := rfl
  rw [hAB]
  unfold metricTrace0S2InBasis
  simp only [Tensor0SSpace.add_apply, mul_add, Finset.sum_add_distrib]

theorem metricTraceFirstTwoField_smul {s : ℕ}
    (g : SmoothRiemannianMetric I M) (c : Real)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    metricTraceFirstTwoField (I := I) (M := M) g (c • A)
      = c • metricTraceFirstTwoField (I := I) (M := M) g A := by
  classical
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
  refine DFunLike.ext _ _ fun x => ?_
  refine tensor0SSpace_ext (I := I) s x fun tail => ?_
  change Tensor0SSpace.eval
      (metricTraceFirstTwoField (I := I) (M := M) g (c • A) x) tail =
    Tensor0SSpace.eval
      ((c • metricTraceFirstTwoField (I := I) (M := M) g A) x) tail
  have hsplit :
      Tensor0SSpace.eval
          ((c • metricTraceFirstTwoField (I := I) (M := M) g A) x) tail
        = c * Tensor0SSpace.eval
          (metricTraceFirstTwoField (I := I) (M := M) g A x) tail := rfl
  rw [hsplit, metricTraceFirstTwoField_eq_sum, metricTraceFirstTwoField_eq_sum]
  have hcA : (c • A) x = c • A x := rfl
  rw [hcA]
  unfold metricTrace0S2InBasis
  simp only [Tensor0SSpace.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end DifferentialGeometry.Tensor.RSTensor
