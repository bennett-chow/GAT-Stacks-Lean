/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionSectionWinding
public import Smoothability.Topology.ComplexLocalDegree

/-! # Singular local degree of the actual exceptional section

The original right-chart fibre expression induces minus twice identity on integer local homology.
The comparison with Euler evaluation and the exceptional intersection pairing remains separate.
-/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

/-- The actual fibre expression sends nonzero complex numbers to nonzero complex numbers. -/
theorem resolutionSectionRightFiber_mapsTo :
    Set.MapsTo resolutionSectionRightFiber ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
  fun _ hz h => hz ((resolutionSectionRightFiber_eq_zero _).mp h)

/-- The map of local pairs induced by the original right-chart fibre expression. -/
@[expose] def resolutionSectionLocalPairMap :
    TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) ⟶
      TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ) :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ⟨resolutionSectionRightFiber, continuous_resolutionSectionRightFiber⟩)
    resolutionSectionRightFiber_mapsTo

/-- The normalized boundary map is the original inverse-square direction. -/
theorem resolutionSectionLocalPairMap_boundary :
    complexLocalBoundaryMap resolutionSectionLocalPairMap = resolutionSectionBoundaryDirection := by
  ext z
  rw [resolutionSectionLocalPairMap, complexLocalBoundaryMap_ofSubsetMap_apply]
  change ‖resolutionSectionRightFiber z‖⁻¹ • resolutionSectionRightFiber z = _
  rw [resolutionSectionRightFiber_circle, norm_mul, Circle.norm_coe]
  norm_num [Complex.real_smul]
  ring

/-- On actual integer local singular homology, the original section fibre map has degree -2. -/
theorem resolutionSectionLocalPairMap_homology
    (a : relativeModuleHomology ℤ
      (TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)) 2) :
    TopPair.singularHomologyMap resolutionSectionLocalPairMap (ModuleCat.of ℤ ℤ) 2 a =
      (-2 : ℤ) • a := by
  rw [complexLocalHomologyMap_eq_winding, resolutionSectionLocalPairMap_boundary,
    resolutionSectionBoundaryDirection_degree, Circle.degree_expLoop, mul_one]

end Smoothability.Kummer
