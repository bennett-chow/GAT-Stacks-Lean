/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.TrivialThomUniqueness
public import Smoothability.Topology.RelativeModTwoSquareFour
/-! # The original degree-four square of a trivial Thom class vanishes. -/
public section
open Bundle CategoryTheory TauCeti
noncomputable section
namespace Smoothability
variable (B : Type) [TopologicalSpace B] (E : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "P" => TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))
local notation "T" => thomPair E (Bundle.Trivial B E)

/-- The original square of a class pulled back from the rank-four fibre pair vanishes. -/
theorem relativeSqTwoFour_trivialThom_pullback (hE : Module.finrank ℝ E = 4)
    (a : (P).singularCohomology R (ZMod 2) R 4) :
    relativeSqTwoFour T (TopPair.singularCohomologyMap (trivialThomPairMap B E) 4 a) = 0 := by
  have := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_complSingleton_of_ne R R
      (OpenPartialHomeomorph.refl E) (x := 0) (by trivial) hE (by omega : 6 ≠ 4))
  rw [relativeSqTwoFour_natural, Subsingleton.elim (relativeSqTwoFour P a) 0, map_zero]

/-- Every original mod-two Thom class of a trivial rank-four bundle has zero square. -/
theorem relativeSqTwoFour_eq_zero_of_isThomClass_trivial (hE : Module.finrank ℝ E = 4)
    (u : (T).singularCohomology R (ZMod 2) R (Module.finrank ℝ E))
    (hu : IsThomClass E (Bundle.Trivial B E) u) :
    relativeSqTwoFour T (hE ▸ u) = 0 := by
  obtain ⟨a, ha⟩ := exists_span_singularCohomology_complSingleton_eq_top (k := ZMod 2)
    (OpenPartialHomeomorph.refl E) (Set.mem_univ 0)
  have ht : IsThomClass E (Bundle.Trivial B E)
      (TopPair.singularCohomologyMap (trivialThomPairMap B E) (Module.finrank ℝ E) a) := by
    refine isThomClass_iff.mpr ⟨inferInstance, fun b => ?_⟩
    rw [singularCohomologyMap_fiberThomPairMap_trivialThomPairMap]
    exact ha
  have he := (existsUnique_isThomClass_trivial_modTwo B E).unique hu ht
  rw [he]
  have hc (n m : ℕ) (h : n = m) (a : (P).singularCohomology R (ZMod 2) R n) :
      (h ▸ TopPair.singularCohomologyMap (trivialThomPairMap B E) n a) =
        TopPair.singularCohomologyMap (trivialThomPairMap B E) m (h ▸ a) := by
    subst m
    rfl
  rw [hc]
  exact relativeSqTwoFour_trivialThom_pullback B E hE _
end Smoothability
