/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFourHomology
public import Smoothability.Topology.RelativeProductLowHomology
public import Smoothability.Topology.RelativeFieldComparison
/-! # Dropping the actual Spin(4) factor of a trivial Thom pair in low degrees. -/
public section
open CategoryTheory TauCeti
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k] (X : TopCat.{0})
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => TopCat.of (spinGroup (realCliffordForm 4 0))
local notation "P" => topPairProdLeft X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))
local notation "R" => ModuleCat.of k k

theorem isIso_relativeHomology_spinFour_prod_trivialThom [IsSemisimpleRing k]
    (n : ℕ) (hn : n ≤ Module.finrank ℝ E + 2) :
    IsIso (TopPair.singularHomologyMap (topPairProdLeftSnd S P) R n) := by
  let := pathConnectedSpace_spinFour
  apply isIso_relativeHomology_prod_snd k S P 1 n
  intro p q h hp
  by_cases hp2 : p ≤ 2
  · exact Or.inl (subsingleton_spinFour_homology k p (by omega) (by omega))
  · exact Or.inr (subsingleton_trivialThomPair_homology k X E q (by omega))

end Smoothability
namespace Smoothability
variable (K : Type) [Field K] (X : TopCat.{0})
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => TopCat.of (spinGroup (realCliffordForm 4 0))
local notation "P" => topPairProdLeft X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))
local notation "R" => ModuleCat.of K K

theorem isIso_relativeCohomology_spinFour_prod_trivialThom
    (n : ℕ) (hn : n ≤ Module.finrank ℝ E + 2) :
    IsIso (TopPair.singularCohomologyMap («R» := R) (k := K) (M := R)
      (topPairProdLeftSnd S P) n) := by
  have := isIso_relativeHomology_spinFour_prod_trivialThom K X E n hn
  exact isIso_relativeCohomologyMap_of_homology_iso K _ n
end Smoothability
