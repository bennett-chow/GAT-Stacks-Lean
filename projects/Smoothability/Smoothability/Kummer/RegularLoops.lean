/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.LocalReflection
public import Smoothability.Topology.CoveringImageLoops

/-! # Every loop from the actual regular quotient contracts in the resolved surface -/

public section
noncomputable section

open Set Topology CategoryTheory

namespace Smoothability.Kummer

/-- The two-reflection generation argument kills every path between points of one
actual covering fibre, in the fundamental groupoid of the resolved surface. -/
theorem surfaceVector_pathClass_fibre (z w : PuncturedVectorSpace)
    (h : regularVectorProjection z = regularVectorProjection w) :
    surfaceVectorProjection.pathClass z w ≍
      𝟙 (FundamentalGroupoid.mk (surfaceVectorProjection z)) := by
  rcases covering_fibre_generated_by_reflections z w h with ⟨c, rfl⟩ | ⟨c, d, rfl⟩
  · exact surfaceVector_pathClass_reflection c z
  · have h₁ := pathClass_eq_eqToHom surfaceVectorProjection
      (surfaceVectorProjection_reflection c z).symm (surfaceVector_pathClass_reflection c z)
    have h₂ := pathClass_eq_eqToHom surfaceVectorProjection
      (surfaceVectorProjection_reflection d (vectorReflection c z)).symm
      (surfaceVector_pathClass_reflection d (vectorReflection c z))
    have hc := surfaceVectorProjection.pathClass_comp_pathClass z (vectorReflection c z)
      (vectorReflection d (vectorReflection c z))
    rw [h₁, h₂, eqToHom_trans] at hc
    exact (heq_of_eq hc.symm).trans (eqToHom_heq_id_dom _ _ _)

/-- The original regular inclusion induces the trivial homomorphism on fundamental groups. -/
theorem fundamentalGroup_surfaceLeft_range_eq_bot (q : FreeTorusQuotient) :
    (FundamentalGroup.map (OpenGluing.left kummerGluing) q).range = ⊥ := by
  obtain ⟨z, rfl⟩ := regularVectorProjection_surjective q
  exact fundamentalGroup_map_range_eq_bot_of_covering_pathClass regularVectorProjection
    isCoveringMap_regularVectorProjection (OpenGluing.left kummerGluing)
    surfaceVector_pathClass_fibre z

end Smoothability.Kummer
