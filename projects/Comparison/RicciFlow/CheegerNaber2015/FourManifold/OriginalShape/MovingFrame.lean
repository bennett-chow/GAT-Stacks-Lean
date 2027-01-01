/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.ChernInvariant
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Curvature.ContinuousEvaluation

/-! Continuity of the original Hessian and full curvature on moving hypersurface frames. -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator Geometry.Curvature
  Geometry.Riemannian Tensor0SBundle Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {P : Type*} [TopologicalSpace P]

/-- The metric Hessian acts continuously on vectors varying over any continuous base map. -/
theorem continuous_hessian_along (g : SmoothRiemannianMetric (𝓡 4) M) {u : M → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u) {j : P → M} (hj : Continuous j)
    (a b : ∀ z, TangentSpace (𝓡 4) (j z))
    (ha : Continuous (fun z => (⟨j z, a z⟩ : TangentBundle (𝓡 4) M)))
    (hb : Continuous (fun z => (⟨j z, b z⟩ : TangentBundle (𝓡 4) M))) :
    Continuous (fun z => hessFun g u (j z) (a z) (b z)) := by
  let S := hessianSec (metricCov g) (metricCov_smooth g) u hu
  let V : Fin 2 → ∀ z, TangentSpace (𝓡 4) (j z) := ![a,b]
  have hV (i : Fin 2) : Continuous (fun z => (⟨j z, V i z⟩ : TangentBundle (𝓡 4) M)) := by
    fin_cases i <;> assumption
  have h := TensorMultilinear.continuous_section_apply_base j hj (fun z => S (j z))
    (S.contMDiff.continuous.comp hj) V hV
  apply h.congr
  intro z
  change S (j z) (fun i => V i z) = _
  rw [show (fun i => V i z) = vec2 (I := 𝓡 4) (x := j z) (a z) (b z) by
    funext i; fin_cases i <;> rfl]
  exact hessianSec_metricCov_eq_hessFun g hu (j z) (a z) (b z)

/-- Full ambient curvature is continuous on four independently moving tangent vectors.
This includes off-diagonal entries of the tangential Ricci contraction. -/
theorem continuous_curvature_along (g : SmoothRiemannianMetric (𝓡 4) M) {j : P → M}
    (hj : Continuous j) (a b c d : ∀ z, TangentSpace (𝓡 4) (j z))
    (ha : Continuous (fun z => (⟨j z, a z⟩ : TangentBundle (𝓡 4) M)))
    (hb : Continuous (fun z => (⟨j z, b z⟩ : TangentBundle (𝓡 4) M)))
    (hc : Continuous (fun z => (⟨j z, c z⟩ : TangentBundle (𝓡 4) M)))
    (hd : Continuous (fun z => (⟨j z, d z⟩ : TangentBundle (𝓡 4) M))) :
    Continuous (fun z => metricRm04StandardAt g (j z) (a z) (b z) (c z) (d z)) := by
  let V : Fin 4 → ∀ z, TangentSpace (𝓡 4) (j z) := ![a,b,c,d]
  have hV (i : Fin 4) : Continuous (fun z => (⟨j z, V i z⟩ : TangentBundle (𝓡 4) M)) := by
    fin_cases i <;> assumption
  have h := TensorMultilinear.continuous_section_apply_base j hj (fun z => metricRm04 g (j z))
    ((metricRm04 g).contMDiff.continuous.comp hj) V hV
  apply h.congr
  intro z
  rw [metricRm04_apply]
  rfl

end DifferentialGeometry.FourManifold
