/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.IsLocalHomeomorph

/-! # Local injectivity on an arbitrary restricted source -/
set_option autoImplicit false
open Set
namespace RicciFlow.Topology

/-- Local homeomorphisms remain locally injective after restriction, even when
that restriction has a boundary and is not open. -/
theorem isLocallyInjective_domRestrict_of_localHomeomorphOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {K : Set X} (hloc : IsLocalHomeomorphOn f K) :
    IsLocallyInjective (K.domRestrict f) := by
  intro x
  obtain ⟨e, hx, hfe⟩ := hloc x x.property
  refine ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val, hx, ?_⟩
  intro a ha b hb hab
  apply Subtype.ext
  apply e.injOn ha hb
  rw [← hfe]
  exact hab

end RicciFlow.Topology
