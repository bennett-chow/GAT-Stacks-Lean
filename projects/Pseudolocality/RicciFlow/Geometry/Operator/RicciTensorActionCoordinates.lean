/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HessianTensorCoordinates
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci

/-! # Actual Ricci endomorphism action in orthonormal tensor coordinates -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual Ricci endomorphism acts on every covariant tensor slot
with the actual orthonormal Ricci components. -/
theorem covariant_ricci_action_components (g : SmoothRiemannianMetric I M)
    {n s : ℕ} (x : M) (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := I) s x) (slots : Fin s → Fin n) :
    covariantEndomorphismAction0S T
      (ricciEndAt g (metricRicciAt g x)).toContinuousLinearMap (fun i => basis (slots i)) =
      ∑ r : Fin s, ∑ d : Fin n,
        metricRicciAt g x (vec2 (basis (slots r)) (basis d)) *
          T (Function.update (fun i => basis (slots i)) r (basis d)) := by
  classical
  rw [covariantEndomorphismAction0S_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := tensor0S_apply_slot_orthonormal g x basis horth T
    (fun i => basis (slots i)) r (ricciEndAt g (metricRicciAt g x) (basis (slots r)))
  simpa only [LinearMap.coe_toContinuousLinearMap', ricciEnd_inner] using h

end RicciFlow.Geometry.Operator
