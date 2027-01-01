/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.OverlapHomology
public import Smoothability.Topology.IntegralFirstCohomologyTransfer
public import Smoothability.Topology.ModuleCohomologyHomotopy

/-! # Integral first cohomology of the original exceptional attachment domain -/

public section
noncomputable section

open CategoryTheory

namespace Smoothability.Kummer

/-- The actual double cover annihilates first integral homology of the singular overlap by two. -/
theorem singularModelRegular_homologyOne_two (a : singularModuleHomology ℤ 1 singularModelRegular) :
    2 • a = 0 := by
  let := smallPuncturedVector_homology_subsingleton ℤ (n := 1) (by decide) (by decide)
  exact singularFirstHomology_nsmul_eq_zero_of_covering
    (p := TopCat.ofHom smallPuncturedQuotientMap)
    isQuotientCoveringMap_smallPuncturedQuotientMap.isCoveringMap
    isQuotientCoveringMap_smallPuncturedQuotientMap.finite_fiber
    smallPuncturedQuotientMap_degree a

instance singularModelRegular_integralCohomologyOne :
    Subsingleton (singularModuleCohomology ℤ 1 singularModelRegular) :=
  integralFirstCohomology_subsingleton_of_annihilator singularModelRegular 2 (by decide)
    singularModelRegular_homologyOne_two

/-- First integral cohomology of the original punctured bounded resolution is zero. -/
instance resolutionBallRegular_integralCohomologyOne :
    Subsingleton (singularModuleCohomology ℤ 1 resolutionBallRegular) :=
  (singularModuleCohomologyHomotopyEquiv ℤ 1
    resolutionBallRegularHomeomorph.toHomotopyEquiv).surjective.subsingleton

end Smoothability.Kummer
