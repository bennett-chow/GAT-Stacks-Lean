/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit

/-! PaperLean type and axiom check for the cone limit at a good slice over its
children. -/

open RicciFlow.Bamler.Structure

#check @codimTwoConeSliceLimit_of_children
#print axioms codimTwoConeSliceLimit_of_children
#print axioms CodimTwoConeFamily.chart_tight
#check @codimTwoConeSliceLimitGen_of_children
#print axioms codimTwoConeSliceLimitGen_of_children
#print axioms CodimTwoConeFamilyGen.chart_tight
#check @codimTwoConeSliceLimit_of_open_children
#print axioms codimTwoConeSliceLimit_of_open_children
#print axioms codimTwoConeLinkVolume
#print axioms codimTwoConeGaussian_halfSpace
#check @codimTwoConeSliceLimitGen_of_open_children
#print axioms codimTwoConeSliceLimitGen_of_open_children
#print axioms codimTwoConeLinkVolumeGen
