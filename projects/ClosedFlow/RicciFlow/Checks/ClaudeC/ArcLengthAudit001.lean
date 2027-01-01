/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.ArcLengthCircleProof

/-! # PaperLean audit of `ArcLengthCircleStatement`

PaperLean evidence only; the official stages were not run, at the user's direction.
-/

open RicciFlow.Analysis.Manifold

#print ArcLengthCircleStatement
#print IsArcLengthCircle
#check @arcLengthCircleStatement
#print axioms arcLengthCircleStatement
#print axioms arcLengthCircle_exists_periodic_orbit
#print axioms arcLengthCircle_exists_unit_vectorField
#print axioms arcLengthCircle_map_restrict_Ioo
#print axioms arcLengthCircle_volume_eq
#print axioms arcLengthCircle_injOn_Ico_add
