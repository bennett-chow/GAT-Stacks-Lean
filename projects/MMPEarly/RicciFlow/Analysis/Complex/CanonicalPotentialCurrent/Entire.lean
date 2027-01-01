/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.Assembly
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.ConsumerProofs

/-!
# The entire canonical potential current theorem (the related development)

`allConsumers` applies the full family at universe level `0` (Helper2 unit P3b,
`allConsumers_of_family`); `entireFamilyTheorem` collects the full family, the literal original
correspondence, every consumer and the derivation of the consumers from the family.
-/

namespace ComplexManifold.PotentialCurrent.Consumers

universe uE uM

/-- **All consumers**, with produced witnesses, by applying the family at universe level `0`. -/
theorem allConsumers : AllConsumers :=
  ConsumerProofs.allConsumers_of_family fullFamilyContract

/-- **THE ENTIRE THEOREM** of the implementation phase. -/
theorem entireFamilyTheorem : EntireFamilyTheorem.{uE, uM} :=
  ⟨fullFamilyContract, Original.originalImpliedByFamily, allConsumers,
    ConsumerProofs.familyAppliesToConsumers⟩

end ComplexManifold.PotentialCurrent.Consumers
