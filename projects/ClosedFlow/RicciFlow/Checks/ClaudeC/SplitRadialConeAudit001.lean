import RicciFlow.Bamler.Structure.SplitRadialConeStructure

/-! Axiom audit of the split radial cone structure and its three geometric children
(Claude C). -/

open RicciFlow.Bamler.Structure

#print GradientBracketVanishingStatement
#print GradientPairingDerivStatement
#print ConeBranchVolumeStatement
#check @SplitRadialCone.gradientBracketVanishing
#print axioms SplitRadialCone.gradientBracketVanishing
#check @SplitRadialCone.gradientPairingDeriv
#print axioms SplitRadialCone.gradientPairingDeriv
#check @SplitRadialCone.isOpen_image_and_setLIntegral_image_of_isometry
#print axioms SplitRadialCone.isOpen_image_and_setLIntegral_image_of_isometry
#check @SplitRadialCone.coneBranchVolume
#print axioms SplitRadialCone.coneBranchVolume
#check @splitRadialConeStructure_of_children
#print axioms splitRadialConeStructure_of_children
#check @splitRadialConeStructure
#print axioms splitRadialConeStructure
