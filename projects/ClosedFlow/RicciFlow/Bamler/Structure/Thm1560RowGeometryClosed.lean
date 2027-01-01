/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem1516gRowGeometryProof
import RicciFlow.Bamler.Structure.Thm1560SharpThm924Proof
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusSuperlevelProof
import RicciFlow.Bamler.Structure.Thm1560Thm1569NashDischarged

/-! # Consequences of the row geometry of Theorem 9.24

`lem1516gRowGeometry` discharges `Lem1516gRowGeometryStatement`. This file records the closed
consequences: Lemma 15.16(g) (`lem1516g`), the slab-radius clauses (v) and its finite form, (vi)
over the volume child, and Claim 15.65 without the 15.16(g) hypothesis. -/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 15.16(g)** (Bamler III `Lem_tdrrm` (g)), unconditional. -/
theorem lem1516g [NeZero (Module.finrank ℝ E)] : Lem1516gStatement.{u} E :=
  lem1516g_of_rowGeometry lem1516gRowGeometry

/-- **Slab radius, finite-radius unscathedness** (Bamler II Theorem 9.24), unconditional. -/
theorem thm1560SlabRadiusFiniteUnscathed : Thm1560SlabRadiusFiniteUnscathedStatement.{u} E :=
  thm1560SlabRadiusFiniteUnscathed_of_rowGeometry lem1516gRowGeometry

/-- **Slab radius clause (v), unscathed neighbourhoods**, unconditional. -/
theorem thm1560SlabRadiusUnscathed : Thm1560SlabRadiusUnscathedStatement.{u} E :=
  thm1560SlabRadiusUnscathed_of_rowGeometry lem1516gRowGeometry

/-- **Slab radius clause (vi), compact superlevel sets**, over the volume child. -/
theorem thm1560SlabRadiusSuperlevel_of_volume
    (hvol : Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelStatement.{u} E :=
  thm1560SlabRadiusSuperlevel_of_children thm1560SlabRadiusUnscathed hvol

/-- **Claim 15.65 (`Thm1560WorldlineStatement`)** with 15.45 (a)' and 15.16(g) discharged. -/
theorem thm1560Worldline_of_children''' {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hN : Thm1560NashConstancyStatement.{u} E n Δ)
    (hLoc : Thm1560LocalSurvivalStatement.{u} E n Δ)
    (hSmall : Thm1560SmallScaleNashStatement.{u} E n Δ) :
    Thm1560WorldlineStatement.{u} E n Δ :=
  thm1560Worldline_of_children'' hRic hK lem1516g hN hLoc hSmall

end RicciFlow.Bamler.Structure
