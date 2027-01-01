/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastBaseChangeTransportChildren
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindowReindex

/-! # Child 7 of (a′): ambient extension and reindexing

`extendAmbientReindexPoint` proves `ExtendAmbientReindexPointStatement`
(`CentredPastBaseChangeTransportChildren.lean`): the ambient extension of a reindexed
correspondence and the reindexing of the ambient extension have the same embedding times and
the same ambient cross-distances, so point convergence transfers
(`Correspondence.pointConvergesWithin_extendAmbient_reindex_iff`).
-/

set_option autoImplicit false

universe u

namespace RicciFlow.Bamler.Structure

/-- **Child 7** of (a′): point convergence within the ambient extension of a reindexed
correspondence is point convergence within the reindexing of the ambient extension. -/
theorem extendAmbientReindexPoint : ExtendAmbientReindexPointStatement.{u} := by
  intro _ _ _ _ C hAB ρ T x J h
  exact (C.pointConvergesWithin_extendAmbient_reindex_iff hAB (Option.map ρ) T x J).1 h

end RicciFlow.Bamler.Structure
