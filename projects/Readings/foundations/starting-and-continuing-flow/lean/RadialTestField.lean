/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial.Basic

/-! # A radial test vector field for the tensor maximum principle -/

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology

namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)]

/-- The radial extension takes the prescribed value at the center. Its first
covariant derivative and its repeated derivative in each direction vanish there. -/
theorem radialTestField_at_center (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    let V := radialTransportSection (I := I) g p v
    let D := LeviCivita (I := I) g
    V p = v ∧ ContMDiffAt I I.tangent ∞ (T% V) p ∧
      ∀ X : TangentSpace I p, D.toFun V p X = 0 ∧
        D.toFun (fun y => D.toFun V y (coordExtensionTangent (I := I) p X y)) p X = 0 := by
  obtain ⟨U, hU, _, hVU⟩ := radialTransportSection_contMDiffOn (I := I) g p v
  have hV := hVU.contMDiffAt hU
  refine ⟨radialTransportSection_center (I := I) g p v 0 (by
    simpa using radialRadius_pos (I := I) g p), hV, ?_⟩
  intro X
  exact ⟨radialTransportSection_nabla_center_zero g p v X (hV.mdifferentiableAt (by simp)),
    radialTransportSection_nabla2_center_zero g p v X hV⟩

end RicciFlow
