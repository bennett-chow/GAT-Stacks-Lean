/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.UnitFillingSmooth

/-! Refilling a puncture in a closed oriented smooth three-manifold.
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3. -/

set_option autoImplicit false

namespace RicciFlow.Book.Reconstruction

open DifferentialGeometry.Topology
open ConnectedSumUnit
open scoped Manifold ContDiff

universe u

-- BEGIN READER sphere_summand
theorem sphere_summand (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum M standardThreeSphereLift.{u}).toClosedOrientedManifold
      M.toClosedOrientedManifold) ∧
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
      M.toClosedOrientedManifold) := by
  exact ⟨connectedSum_sphere_right M, connectedSum_sphere_left M⟩
-- END READER sphere_summand

-- BEGIN READER filling_on_punctured_side
theorem filling_on_punctured_side {M : ConnectedClosedOrientedManifold.{u} 3}
    {c : OrientedBallChart M.toClosedOrientedManifold}
    {d : OrientedBallChart standardThreeSphereLift.{u}.toClosedOrientedManifold}
    {a : BoundaryAttachment} (F : UnitFilling c d a)
    (collar : BallComplementCollar F) (smooth : BallComplementSmooth F) :
    letI := ConnectedSumQuotient.csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
    letI := ConnectedSumQuotient.csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
      (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
      (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
    ∃ e : ConnectedSumQuotient c.toBallChart d.toBallChart a.1.toHomeomorph
        ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      ∀ x : c.toBallChart.Punctured,
        e (ConnectedSumQuotient.inl c.toBallChart d.toBallChart a.1.toHomeomorph x) = x.val := by
  let _ := ConnectedSumQuotient.csChartedSpace c.toBallChart d.toBallChart a.1.toHomeomorph
  let _ := ConnectedSumQuotient.csIsManifold c.toBallChart d.toBallChart a.1.toHomeomorph
    (ConnectedSumQuotient.contDiffOn_reflectMap a.1)
    (ConnectedSumQuotient.contDiffOn_reflectMapInv a.1)
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective
    (isLocalDiffeomorph_quotientMap F collar smooth) (quotientMap_bijective F), ?_⟩
  intro x
  rfl
-- END READER filling_on_punctured_side

#print axioms sphere_summand
#print axioms filling_on_punctured_side

end RicciFlow.Book.Reconstruction
