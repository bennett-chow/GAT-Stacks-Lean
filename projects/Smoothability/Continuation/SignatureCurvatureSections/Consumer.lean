import Continuation.SignatureCurvatureSections.All
import Continuation.SignatureTensorFields.KulkarniNomizu
import Continuation.SignatureCurvatureOperator.MetricTensor
import Continuation.SignatureMetricHodge.MetricComparison

/-! Consumers of the original smooth metric and curvature tensors. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section FiniteRegularity
variable (n : WithTop ℕ∞) [IsManifold I 1 M] [IsManifold I (n + 1) M]

example (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    g.toTensor0S x v = g.inner x (v 0) (v 1) :=
  g.toTensor0S_apply x v

example (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) n
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x (g.toTensor0S x)) :=
  g.toTensor0S.contMDiff
end FiniteRegularity

variable [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricTensorField g x ![v, v] = g.inner x v v := by
  simp

example (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x)
    (hv : v ≠ 0) : 0 < metricTensorField g x ![v, v] := by
  simpa using g.pos x v hv

example (g : SmoothRiemannianMetric I M) (x : M) :
    kulkarniNomizuField (metricTensorField g) (metricTensorField g) x ∈
      algebraicCurvatureTensorSubmodule (I := I) x := by
  apply kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule
  all_goals
    intro u v
    simpa using g.symm x u v

example (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (huv : g.inner x u v = 0) :
    kulkarniNomizuField (metricTensorField g) (metricTensorField g) x
      ![u, v, u, v] = 2 := by
  have hvu : g.inner x v u = 0 := (g.symm x v u).trans huv
  norm_num [kulkarniNomizuField_apply, hu, hv, huv, hvu]

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

section Curvature
variable [T2Space M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 g x = metricRm04At g x := metricRm04_apply g x

example (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 4 ℝ E) x (metricRm04 g x)) :=
  (metricRm04 g).contMDiff

example (g : SmoothRiemannianMetric I M)
    (X Y Z W : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    metricRm04 g x (vec4 (X x) (Y x) (Z x) (W x)) =
      g.inner x (W x) (connectionRiemannCurvatureField (metricCov g)
        (fun p => X p) (fun p => Y p) (fun p => Z p) x) :=
  CovariantDerivative.rm04Section_apply_smooth g (metricCov g) (metricCov_smooth g) X Y Z W x

example [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 g x ∈ algebraicCurvatureTensorSubmodule (I := I) x := by
  rw [metricRm04_apply]
  exact metricRm04At_mem_algebraicCurvatureTensorSubmodule g x

example [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRm04 g x (vec4 X Y Z W) =
      g.inner x ((_root_.CovariantDerivative.leviCivitaConnection I M).curvatureTensor
        x X Y Z) W := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRm04_apply]
  exact metricRm04At_eq_curvatureTensor g x X Y Z W
example [Subsingleton E] (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 4 → TangentSpace I x) : metricRm04 g x v = 0 := by
  apply (metricRm04 g x).map_coord_zero 0
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
  exact Subsingleton.elim _ _
end Curvature
