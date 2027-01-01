/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof
import RicciFlow.Bamler.Structure.Thm1560RicciFlatKernelProof

/-! # Theorem 15.60: the Ricci energy detects `Ric ≠ 0`, unconditionally

Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, first sentence. Both floors are proved
(`thm1560RicciFloor`, `thm1560SliceVolumeFloor`), so `Thm1560RicciEnergyDetectsStatement`
holds outright, and `Ric = 0` on the regular part of the window limit rests only on the glue
maps and `ℛ ⊆ ℛ*`. Composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Ricci energy detects a non-zero limit Ricci tensor**, unconditionally. -/
theorem thm1560RicciEnergyDetects : Thm1560RicciEnergyDetectsStatement.{u} E :=
  thm1560RicciEnergyDetects_of_floors thm1560RicciFloor thm1560SliceVolumeFloor

/-- **`Ric = 0` on the window limit** over the glue maps and `ℛ ⊆ ℛ*` only. -/
theorem thm1560RicciFlat_of_glue_star (hglue : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) : Thm1560RicciFlatStatement.{u} E :=
  thm1560RicciFlat_of_glue hglue hstar thm1560RicciEnergyDetects

end RicciFlow.Bamler.Structure
