/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreUnscathedProof

/-! Axiom audit (Claude A): `CentredLimitCentreUnscathedStatement` over Lane C's smooth
neighbourhood statement and its centre forward survival statement
(`CentredLimitCentreUnscathedProof.lean`). -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms centreFullHeights
#print axioms isUnscathed_of_centreFullHeights
#print axioms centredLimitCentre_smoothNbhd_window
#print axioms centredLimitCentre_restrict_time
#print axioms centredLimitCentreUnscathed_of_survival
