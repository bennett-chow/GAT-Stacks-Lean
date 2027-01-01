/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.HeatHessianEvolution
import RicciFlow.Geometry.Operator.HessianTensorCoordinates

/-! # Actual Hessian tensor identification and time derivative -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b t : ℝ}

/-- The canonical Hessian field equals the actual intrinsic Hessian tensor. -/
theorem metricNabla_differential_eq_hessTensorAt
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    metricNabla0S g (duSec u hu) x = hessTensorAt g u x := by
  ext slots
  have hv : slots = vec2 (slots 0) (slots 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, metricNabla_differential_eq_hessFun, hessTensorAt_apply]

/-- The actual Hessian tensor has the actual scalar heat time derivative,
with its full covector connection-variation correction. -/
theorem heat_hessian_tensor_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) (hflow : IsRicciFlowOn g (Icc a b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (ht : t ∈ Ioo a b) (x : M) (slots : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun r => hessTensorAt (g r) (u r) x slots)
      ((hessTensorAt (g t) (laplacian (LeviCivita (g t)) (g t) (u t)) x -
        bilinearCovectorComp (leviCivitaVariation g t x) (differential1FormFun (u t) x))
          slots) t := by
  have hv : slots = vec2 (slots 0) (slots 1) := by
    funext i
    fin_cases i <;> rfl
  have h := heat_hessian_hasDerivAt g hflow u hu heq ht x (slots 0) (slots 1)
  have hcorr : bilinearCovectorComp (leviCivitaVariation g t x)
      (differential1FormFun (u t) x) (vec2 (slots 0) (slots 1)) =
      mvfderiv (I := I) (u t) x (leviCivitaVariation g t x (slots 1) (slots 0)) := by
    rw [← Tensor0SSpace.eval_eq, bilinearCovectorComp_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) (u t) x _
  have he : (fun r => hessTensorAt (g r) (u r) x slots) =
      (fun r => hessFun (g r) (u r) x (slots 0) (slots 1)) := by
    funext r
    rw [hv, hessTensorAt_apply]
    rfl
  rw [he]
  rw [Tensor0SSpace.sub_apply, hv, hessTensorAt_apply, hcorr]
  exact h

end RicciFlow.Geometry.Operator
