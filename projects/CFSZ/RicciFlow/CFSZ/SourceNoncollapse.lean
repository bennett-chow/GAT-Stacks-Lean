/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import RicciFlow.CFSZ.Specifications
import RicciFlow.Geometry.Flow.RicciFlow.ScalarNoncollapseFour

/-!
# Scalar noncollapsing of the closed flow in a CFSZ blow-up witness

This proves the source theorem for the actual flow stored in the specification.
The pointed-limit inheritance theorem is still an open blueprint node.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff

namespace RicciFlow.CFSZ

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Every positive scale has one scalar noncollapsing constant for the source flow. -/
theorem FiniteTimeBlowupSlice.source_scalar_noncollapse {L : PointedFourManifold}
    (B : FiniteTimeBlowupSlice L) {rho : ℝ} (hrho : 0 < rho) :
    StrongScalarNoLocalCollapsing B.flow rho := by
  let : CompactSpace B.ambient.M := B.compact
  let : ConnectedSpace B.ambient.M := B.connected
  have hdim : Module.finrank ℝ ModelSpace = 4 := by simp [ModelSpace]
  let : NeZero (Module.finrank ℝ ModelSpace) := ⟨by rw [hdim]; decide⟩
  exact strongScalarNoLocalCollapsing_four B.finalTime_pos B.flow B.isFlow
    hdim hrho

end RicciFlow.CFSZ
