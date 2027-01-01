import Continuation.SignatureMixedCurvature.All
import Continuation.SignatureOriginalCurvature.MetricComparison
import Continuation.SignatureMetricHodge.MetricComparison

/-! Consumers for original mixed curvature, finite regularity and tensor application. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (m : WithTop ℕ∞) [IsManifold I 1 M] [IsManifold I (m + 1) M]

example {r s : ℕ} (T : TensorRSField (I := I) (M := M) m r s)
    (θ : Tensor0SField (I := I) (M := M) m r) (x : M) :
    tensorRSFieldApplyInput m T θ x = T x (θ x) :=
  tensorRSField_applyInput_apply m T θ x

example {r s : ℕ} (T : TensorRSField (I := I) (M := M) m r s)
    (θ : Tensor0SField (I := I) (M := M) m r) :
    ContMDiff I (I.prod 𝓘(𝕜, Tensor0SModel s 𝕜 E)) m
      (fun x => TotalSpace.mk' (Tensor0SModel s 𝕜 E) x (tensorRSFieldApplyInput m T θ x)) :=
  (tensorRSFieldApplyInput m T θ).contMDiff

example (x : M) : Tensor0SField.one0 (I := I) (M := M) m x Fin.elim0 = 1 :=
  Tensor0SField.one0_apply m x Fin.elim0

example (T : Tensor0SField (I := I) (M := M) m 0) :
    ContMDiff I 𝓘(𝕜, 𝕜) m (fun x => T x Fin.elim0) := by
  intro x
  have h := TensorMultilinear.contMDiffAt_section_apply (fun x => T x)
    (T.contMDiff x) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  convert h using 1
  funext y
  change T y Fin.elim0 = T y _
  congr 1
  funext i
  exact Fin.elim0 i

example {n : ℕ} (T : Tensor0SField (I := I) (M := M) m n)
    (v : Fin n → ContMDiffSection I E m (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(𝕜, 𝕜) m (fun x => T x (fun i => v i x)) := by
  intro x
  exact TensorMultilinear.contMDiffAt_section_apply (fun x => T x)
    (T.contMDiff x) (fun i x => v i x) (fun i => (v i).contMDiff x)
end General

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm13 g x = metricRm13At g x := metricRm13_apply g x

example (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 1 3 ℝ E)) ∞
      (fun x => TotalSpace.mk' (TensorRSModel 1 3 ℝ E) x (metricRm13 g x)) :=
  (metricRm13 g).contMDiff

example (g : SmoothRiemannianMetric I M) (x : M) (X Y Z W : TangentSpace I x) :
    metricRm04 g x (vec4 X Y Z W) =
      metricRm13 g x (dualToCotangent ((tangentFlatLinear g x) W)) (vec3 X Y Z) := by
  rw [metricRm04_apply, metricRm13_apply]
  exact CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
    g (metricCov g) (metricCov_smooth g) X Y Z W

example [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (X Y Z : TangentSpace I x) :
    metricRm13 g x α (vec3 X Y Z) = cotangentToDual α
      (riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita g) x X Y Z) := by
  rw [metricRm13_apply]
  exact metricRm13At_apply_riemannOp g x α X Y Z

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm
end Real
