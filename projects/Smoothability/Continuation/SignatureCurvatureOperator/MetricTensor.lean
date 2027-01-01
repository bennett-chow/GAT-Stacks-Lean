import Continuation.SignatureCurvatureOperator.MetricOrthogonal
import Continuation.SignatureCurvatureOperator.AlgebraicTensor
import Continuation.SignatureTensorMetrics.TensorMetric
import Continuation.SignatureOriginalCurvature.MetricSymmetries

/-! Original curvature operator: MetricTensor declarations and proofs. -/

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

noncomputable def algebraicCurvatureTensorProjection
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor04At (I := I) (M := M) x →ₗ[Real]
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
  MetricFiberData.submoduleProjection
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)

theorem algebraicCurvatureTensorProjection_inner
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor04At (I := I) (M := M) x)
    (B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4
        (algebraicCurvatureTensorProjection (I := I) g x A :
          Tensor04At (I := I) (M := M) x) B =
      inner0S (I := I) g x 4 A B :=
  MetricFiberData.submoduleProjection_inner
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A B

@[simp]
theorem algebraicCurvatureTensorProjection_coe
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    algebraicCurvatureTensorProjection (I := I) g x
        (A : Tensor04At (I := I) (M := M) x) = A :=
  MetricFiberData.submoduleProjection_eq_self
    (tensor0SMetricData (I := I) g x 4)
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A A.2

theorem algebraicCurvatureTensorProjection_eq_self
    (g : SmoothRiemannianMetric I M) (x : M)
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (algebraicCurvatureTensorProjection (I := I) g x A :
      Tensor04At (I := I) (M := M) x) = A :=
  congrArg Subtype.val
    (MetricFiberData.submoduleProjection_eq_self
      (tensor0SMetricData (I := I) g x 4)
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A hA)

theorem algebraicCurvatureTensorProjection_norm_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor04At (I := I) (M := M) x) :
    tensor04FiberNorm (I := I) g x
        (algebraicCurvatureTensorProjection (I := I) g x A :
          Tensor04At (I := I) (M := M) x) ≤
      tensor04FiberNorm (I := I) g x A := by
  unfold tensor04FiberNorm tensor0SFiberNorm normSq0S
  exact Real.sqrt_le_sqrt
    (MetricFiberData.submoduleProjection_inner_self_le
      (tensor0SMetricData (I := I) g x 4)
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) A)

variable [T2Space M] [BoundarylessManifold I M]

theorem metricRm04At_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04At (I := I) (M := M) g x ∈
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x := by
  apply mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mpr
  exact ⟨metricRm04At_antisymm_first g x,
    metricRm04At_antisymm_last g x, metricRm04At_cyclic_eq_zero g x⟩

noncomputable def metricAlgebraicCurvatureTensorAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
  ⟨metricRm04At (I := I) (M := M) g x,
    metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (M := M) g x⟩

@[simp]
theorem metricAlgebraicCurvatureTensorAt_coe
    (g : SmoothRiemannianMetric I M) (x : M) :
    (metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x :
      Tensor04At (I := I) (M := M) x) =
        metricRm04At (I := I) (M := M) g x :=
  rfl

end DifferentialGeometry.Geometry.Curvature
