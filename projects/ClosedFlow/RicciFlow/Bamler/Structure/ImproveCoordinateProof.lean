/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinate
import RicciFlow.Bamler.Structure.ImproveCoordinateClaim

/-! # Improving an approximate coordinate

Bamler III, arXiv:2009.03243v2, `Lem_improve_coordinate`, with the spacetime `L²`
closeness of `Lem128Statement`, from Claim 12.14 (`claim1214`) and Lemma 12.4.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

universe uE uH uM

/-- **Bamler III, `Lem_improve_coordinate`**, with the spacetime closeness. -/
theorem lem128 : Lem128Statement.{uE, uH, uM} :=
  lem128_of_claim1214 claim1214

end RicciFlow.Bamler.Structure
