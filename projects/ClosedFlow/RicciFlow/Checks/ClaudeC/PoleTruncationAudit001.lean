/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleTruncationTransfer

/-! # PaperLean audit of the truncation at a pole

PaperLean evidence only; the official stages were not run, at the user's direction.
-/

open RicciFlow.Bamler.Structure

#check (noncollapsedRFLimitPoleTruncation : NoncollapsedRFLimitPoleTruncationStatement)
#print axioms noncollapsedRFLimitPoleTruncation
#print axioms noncollapsedRFLimitPoleTruncation_of_children
#print axioms noncollapsedRFLimitPoleTruncationLimit
#print axioms noncollapsedRFLimitPoleTruncationCorrespondence
#print axioms poleTruncCorrespondence_tendsto
#print axioms poleTrunc_pointConvergesWithin
