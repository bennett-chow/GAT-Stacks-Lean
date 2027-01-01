import Continuation.SignatureOriginalCurvature.MetricComparison
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-! Algebraic symmetries of the original metric curvature tensor. -/

noncomputable section
open Bundle _root_.CovariantDerivative
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The original four-tensor is the lowered curvature tensor of the same metric. -/
theorem metricRm04At_eq_riemannCurvatureTensor (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRm04At g x (vec4 X Y Z W) =
      (_root_.CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor
        x X Y Z W := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact metricRm04At_eq_curvatureTensor g x X Y Z W

/-- Antisymmetry in the first pair of the original curvature slots. -/
theorem metricRm04At_antisymm_first (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At g x (vec4 X Y Z W) = -metricRm04At g x (vec4 Y X Z W) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [metricRm04At_eq_riemannCurvatureTensor]
  exact (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x X Y Z W

/-- Antisymmetry in the last pair follows from compatibility with the given metric. -/
theorem metricRm04At_antisymm_last (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At g x (vec4 X Y Z W) = -metricRm04At g x (vec4 X Y W Z) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [metricRm04At_eq_riemannCurvatureTensor]
  exact IsMetricCompatible.riemannCurvatureTensor_antisymm_last
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I) x X Y Z W

/-- Pair interchange for the original metric curvature slots. -/
theorem metricRm04At_swap_pairs (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At g x (vec4 X Y Z W) = metricRm04At g x (vec4 Z W X Y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [metricRm04At_eq_riemannCurvatureTensor]
  exact IsMetricCompatible.riemannCurvatureTensor_swap_pairs
    (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
    (torsion_leviCivitaConnection_eq_zero I) x X Y Z W

/-- The first Bianchi identity for the original metric curvature tensor. -/
theorem metricRm04At_cyclic_eq_zero (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At g x (vec4 X Y Z W) + metricRm04At g x (vec4 Y Z X W) +
      metricRm04At g x (vec4 Z X Y W) = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  simp only [metricRm04At_eq_riemannCurvatureTensor]
  exact (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero
      (_root_.CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x X Y Z W

end DifferentialGeometry.Geometry.Curvature
