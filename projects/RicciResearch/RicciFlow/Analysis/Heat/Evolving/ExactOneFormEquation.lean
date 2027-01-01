/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.DifferentialLaplacian
import RicciFlow.Bundle.PartialMfderiv.Time

/-!
# Differentiating the scalar heat equation

The exterior differential is independent of the moving metric. Commuting time
and spatial derivatives and then using the actual rough-Laplacian identity
shows that the differential satisfies the one-form equation. This step does
not require a Ricci-flow equation for the background metric.
-/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The differential of a smooth scalar heat solution satisfies the actual
rough-minus-Ricci one-form equation on the open time domain. -/
theorem scalar_heat_differential_equation
    {U : Set ℝ} (hU : IsOpen U) (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hheat : ∀ r ∈ U, ∀ x : M, HasDerivAt (fun q => u q x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    {r : ℝ} (hr : r ∈ U) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun q => duSec (u q) (u q).contMDiff x (fun _ : Fin 1 => v))
      ((roughLap0SField (g r) (duSec (u r) (u r).contMDiff) x -
        covariantEndomorphismAction0S (duSec (u r) (u r).contMDiff x)
          (ricciSharp (g r) x)) (fun _ : Fin 1 => v)) r := by
  have h := hasDerivAt_mvfderiv_time_of_contMDiffOn hU hr (F := fun q y => u q y) hu
    (BoundarylessManifold.isInteriorPoint (I := I)) v
  have he : (fun y => deriv (fun q => u q y) r) =
      laplacian (LeviCivita (g r)) (g r) (u r) :=
    funext (fun y => (hheat r hr y).deriv)
  rw [he] at h
  rw [roughLap_differential_sub_ricci]
  simpa only [duSec_apply, differential1FormFun_apply_eq_mvfderiv] using h

end RicciFlow.Analysis.Heat.Evolving
