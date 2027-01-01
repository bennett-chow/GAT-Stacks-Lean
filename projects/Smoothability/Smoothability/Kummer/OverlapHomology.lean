/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.LocalHomology
public import Smoothability.Kummer.LocalCovering
public import Smoothability.Topology.HomologyTransfer

/-! # Rational acyclicity in degrees one and two of the actual attachment overlaps -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability.Kummer

/-- Transfer descends the sphere's low-degree vanishing through the actual sign quotient. -/
theorem singularModelRegular_homology_subsingleton (k : Type) [Field k]
    (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : n ≠ 0) (hn' : n ≠ 3) :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of singularModelRegular)) := by
  let := smallPuncturedVector_homology_subsingleton k hn hn'
  exact singularHomology_subsingleton_of_covering
    (p := TopCat.ofHom smallPuncturedQuotientMap)
    isQuotientCoveringMap_smallPuncturedQuotientMap.isCoveringMap
    isQuotientCoveringMap_smallPuncturedQuotientMap.finite_fiber
    smallPuncturedQuotientMap_degree h2 n

/-- The homeomorphism is the actual blowdown on the punctured bounded resolution. -/
theorem resolutionBallRegular_homology_subsingleton (k : Type) [Field k]
    (h2 : (2 : k) ≠ 0) {n : ℕ} (hn : n ≠ 0) (hn' : n ≠ 3) :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of resolutionBallRegular)) := by
  let := singularModelRegular_homology_subsingleton k h2 hn hn'
  exact (resolutionBallRegularHomeomorph.toHomotopyEquiv.singularHomologyIso
    (ModuleCat.of k k) n).toLinearEquiv.injective.subsingleton

instance resolutionBallRegular_rationalHomologyOne_subsingleton :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of resolutionBallRegular)) :=
  resolutionBallRegular_homology_subsingleton ℚ (by norm_num) (by omega) (by omega)

instance resolutionBallRegular_rationalHomologyTwo_subsingleton :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of resolutionBallRegular)) :=
  resolutionBallRegular_homology_subsingleton ℚ (by norm_num) (by omega) (by omega)

end Smoothability.Kummer
