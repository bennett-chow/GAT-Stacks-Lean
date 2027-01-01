/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.DifferentialRoughLaplacian
import RicciFlow.Bundle.PartialMfderiv.Time

/-! # Actual covector heat equation for the differential of a heat solution -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Differentiating the actual scalar heat equation gives the covector heat
identity with its Ricci term. The family needs no Ricci-flow equation here. -/
theorem heat_differential_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    {t : ℝ} (ht : t ∈ J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (heq : ∀ x, HasDerivAt (fun r => u r x) (laplacian (metricCov (g t)) (g t) (u t) x) t)
    (x : M) (v : TangentSpace I x) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    HasDerivAt (fun r => differential1FormFun (I := I) (u r) x (fun _ : Fin 1 => v))
      (roughLap0SField (g t) (duSec (u t) hs) x (fun _ : Fin 1 => v) -
        metricRicciAt (g t) x (vec2 v (gradientFun (g t) (u t) x))) t := by
  let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  change HasDerivAt (fun r => differential1FormFun (I := I) (u r) x
    (fun _ : Fin 1 => v))
    (roughLap0SField (g t) (duSec (u t) hs) x (fun _ : Fin 1 => v) -
      metricRicciAt (g t) x (vec2 v (gradientFun (g t) (u t) x))) t
  rw [roughLap0SField_differential_apply (g t) (u t) hs x v, add_sub_cancel_right]
  have hdt : (fun y => deriv (fun r => u r y) t) = laplacian (metricCov (g t)) (g t) (u t) :=
    funext fun y => (heq y).deriv
  simpa only [differential1FormFun_apply_eq_mvfderiv, hdt] using
    hasDerivAt_mvfderiv_time_of_contMDiffOn hJ ht (hu.of_le (by simp))
      (BoundarylessManifold.isInteriorPoint (I := I)) v

end RicciFlow.Geometry.Operator
