/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.ConnectedSum

/-!
# Restoring the nonseparating neck in Figure 15.1

The two marked balls belong to one connected capped manifold. Their unit
balls are the caps, and their radius-two charts provide disjoint collars.
The restored quotient joins the resulting boundary spheres by a cylinder,
using the standard antipodal boundary identification in oriented coordinates.

Book library revision: bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Run beside its lakefile.toml with: lake lean NonseparatingNeck.lean
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SmoothSelfAttachment

universe u

/-- The identity on the fixed glued quotient compares any two compatible
smoothings. The core, cylinder interior, and two seams cover the quotient. -/
private theorem compare_smoothings {N : ConnectedClosedOrientedManifold.{u} 3}
    {p q : OrientedBallChart N.toClosedOrientedManifold}
    {hpq : Disjoint (p.chart '' Metric.closedBall 0 2) (q.chart '' Metric.closedBall 0 2)}
    {a : BoundaryAttachment} (s t : SmoothSelfAttachment p q hpq a) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      s.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      t.toConnectedClosedOrientedManifold.toClosedOrientedManifold) := by
  let same : s.toConnectedClosedOrientedManifold.Carrier →
      t.toConnectedClosedOrientedManifold.Carrier := fun x => x
  have localSame : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ same :=
    @SelfAttachment.isLocalDiffeomorph_of_comp_local_maps _ _ _ _ p.toBallChart q.toBallChart hpq
      a.val.toHomeomorph s.charts _ _ t.charts
      s.core_localDiffeomorph s.band_localDiffeomorph
      s.lower_localDiffeomorph s.upper_localDiffeomorph same
      t.core_localDiffeomorph t.band_localDiffeomorph
      t.lower_localDiffeomorph t.upper_localDiffeomorph
  let compare := localSame.diffeomorphOfBijective Function.bijective_id
  -- Both orientations restrict to N's orientation on the unchanged core.
  let U := SelfAttachment.coreInterior p.toBallChart q.toBallChart
  let coreS : U → s.toConnectedClosedOrientedManifold.Carrier :=
    SelfAttachment.coreInteriorInclusion p.toBallChart q.toBallChart hpq a.val.toHomeomorph
  let coreT : U → t.toConnectedClosedOrientedManifold.Carrier :=
    SelfAttachment.coreInteriorInclusion p.toBallChart q.toBallChart hpq a.val.toHomeomorph
  let : ConnectedSpace U := SelfAttachment.coreInterior_connected p q hpq
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  refine ⟨⟨compare, compare.preservesOrientation_of_eq_at s.orientation t.orientation (coreS x) ?_⟩⟩
  exact @Manifold.local_orientation_of_comp_eq_at 3 U s.toConnectedClosedOrientedManifold.Carrier
    t.toConnectedClosedOrientedManifold.Carrier _ _ _ s.charts _ t.charts _ s.smooth t.smooth
    coreS same coreT s.core_localDiffeomorph localSame t.core_localDiffeomorph rfl
    (N.orientation.restrictOpen U) s.orientation t.orientation x
    (s.core_preserves_orientation x) (t.core_preserves_orientation x)

/-- Restoring the neck between two marked balls of the same connected capped
three-manifold gives its oriented connected sum with a single S² × S¹. -/
theorem restore_nonseparating_neck
    (N : ConnectedClosedOrientedManifold.{u} 3)
    (p q : OrientedBallChart N.toClosedOrientedManifold)
    (hpq : Disjoint (p.chart '' Metric.closedBall 0 2) (q.chart '' Metric.closedBall 0 2))
    (restored : SmoothSelfAttachment p q hpq boundaryAttachment) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      restored.toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (connectedSum N sphereTwoTimesCircleLift).toClosedOrientedManifold) := by
  -- The geometric construction identifies a smoothing of these very two caps.
  obtain ⟨model, ⟨identify⟩⟩ := exists_smoothSelfAttachment_orientedDiffeomorph N p q hpq
  -- Transport the identification to the given smoothing of the restored neck.
  obtain ⟨sameQuotient⟩ := compare_smoothings restored model
  exact ⟨sameQuotient.trans identify⟩

end DifferentialGeometry.Topology.SmoothSelfAttachment
