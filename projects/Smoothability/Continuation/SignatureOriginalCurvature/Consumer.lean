import Continuation.SignatureOriginalCurvature.All
import Continuation.SignatureMetricHodge.All

/-! Consumers of original curvature, duality, signs and the retained geometric tangent norm. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M)

example (α : Module.Dual ℝ (TangentSpace I x)) :
    cotangentToDual (dualToCotangent α) = α := cotangentToDual_dualToCotangent α

example (α : Tensor0SSpace 1 I x) :
    dualToCotangent (cotangentToDual α) = α := dualToCotangent_cotangentToDual α

example : _root_.CovariantDerivative.ContMDiffCovariantDerivativeLocally (metricCov g) ∞ :=
  metricCov_smooth g

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

variable [T2Space M] [BoundarylessManifold I M] (X Y Z W : TangentSpace I x)

example (α : Tensor0SSpace 1 I x) :
    metricRm13At g x α (vec3 X Y Z) =
      α (fun _ : Fin 1 => riemannOp (LeviCivita g) x X Y Z) :=
  metricRm13At_apply_riemannOp g x α X Y Z

example : metricRm04At g x (vec4 X Y Z W) =
    g.inner x (riemannOp (LeviCivita g) x X Y Z) W := metricRm04At_inner g x X Y Z W

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRm04At g x (vec4 X Y Z W) =
      (_root_.CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor
        x X Y Z W := metricRm04At_eq_riemannCurvatureTensor g x X Y Z W

example : metricRm04At g x (vec4 X X Z W) = 0 := by
  have h := metricRm04At_antisymm_first g x X X Z W
  linarith

example : metricRm04At g x (vec4 X Y Z W) = metricRm04At g x (vec4 Z W X Y) :=
  metricRm04At_swap_pairs g x X Y Z W

example : metricRm04At g x (vec4 X Y Z W) + metricRm04At g x (vec4 Y Z X W) +
    metricRm04At g x (vec4 Z X Y W) = 0 := metricRm04At_cyclic_eq_zero g x X Y Z W
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
  (frame : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x)
open IndexTheory.MetricCurvature4 IndexTheory.CurvatureCoordinates4

example (i j k l : Fin 4) : tensor (coefficients g x frame) i j k l =
    g.inner x (riemannOp (LeviCivita g) x (frame k) (frame l) (frame j)) (frame i) := by
  rw [tensor_coefficients, frameTensor, metricRm04At_inner]

example (p q : Fin 6) : matrix (coefficients g x frame) p q =
    -metricRm04At g x (vec4 (frame (pairLeft p)) (frame (pairRight p))
      (frame (pairLeft q)) (frame (pairRight q))) := by
  rw [← tensor_pair, tensor_coefficients, frameTensor_eq_neg]
end Four
