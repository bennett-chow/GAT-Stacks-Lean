/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusHomology
public import Smoothability.Kummer.QuotientTransfer
public import Smoothability.Topology.ModulePuncturingHomology
public import Smoothability.Topology.HomologyTransfer

/-! # Actual low-degree homology of the punctured torus and the free sign quotient -/

public section
noncomputable section

open Set

namespace Smoothability.Kummer

/-- The original free locus removes exactly the sixteen half-period points. -/
@[expose] def freeTorusComplementHomeomorph : FreeTorus ≃ₜ ↥((range torusFixedPoint)ᶜ) :=
  Homeomorph.setCongr (by
    ext x
    change x ∈ TauCeti.freeLocus ℤˣ Torus ↔ x ∈ (range torusFixedPoint)ᶜ
    rw [mem_freeTorus_iff]
    constructor
    · rintro hx ⟨i, rfl⟩
      exact hx (torusFixedPoint_fixed i)
    · intro hx he
      exact hx (exists_torusFixedPoint x he))

/-- The original punctured torus has the full torus's homology below degree three. -/
@[expose] def freeTorusHomologyEquiv (k : Type) [CommRing k] (n : ℕ) (hn : n + 1 < 4) :
    singularModuleHomology k n FreeTorus ≃ₗ[k] singularModuleHomology k n Torus :=
  (singularModuleHomologyHomeomorph k n freeTorusComplementHomeomorph).trans
    (moduleHomologyComplementFiniteEquiv k n 4 (E := IndexTheory.Donaldson.Model4)
      (by simp) hn (finite_range torusFixedPoint))

/-- The comparison is the original inclusion, which will also control the deck action. -/
theorem freeTorusHomologyEquiv_apply (k : Type) [CommRing k] (n : ℕ) (hn : n + 1 < 4)
    (a : singularModuleHomology k n FreeTorus) :
    freeTorusHomologyEquiv k n hn a =
      singularModuleHomologyMap k n (ContinuousMap.subtypeVal _) a := by
  change singularModuleHomologyMap k n (ContinuousMap.subtypeVal _)
    (singularModuleHomologyHomeomorph k n freeTorusComplementHomeomorph a) = _
  rw [singularModuleHomologyHomeomorph_apply, ← LinearMap.comp_apply,
    ← singularModuleHomologyMap_comp]
  rfl

instance freeTorus_homologyTwo_free (k : Type) [CommRing k] :
    Module.Free k (singularModuleHomology k 2 FreeTorus) :=
  Module.Free.of_equiv (freeTorusHomologyEquiv k 2 (by omega)).symm

instance freeTorus_homologyTwo_finite (k : Type) [CommRing k] [Nontrivial k] :
    Module.Finite k (singularModuleHomology k 2 FreeTorus) :=
  Module.Finite.equiv (freeTorusHomologyEquiv k 2 (by omega)).symm

/-- The actual punctured torus still has six second-homology generators. -/
theorem freeTorus_homologyTwo_finrank (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (singularModuleHomology k 2 FreeTorus) = 6 := by
  rw [(freeTorusHomologyEquiv k 2 (by omega)).finrank_eq]
  exact torus_homologyTwo_finrank k

/-- Transfer makes the actual quotient projection surjective on rational homology. -/
theorem freeQuotient_rationalHomology_projection_surjective (n : ℕ) :
    Function.Surjective (singularModuleHomologyMap ℚ n freeQuotientProjection) :=
  singularHomologyMap_surjective_of_covering
    isQuotientCoveringMap_freeQuotientProjection.isCoveringMap
    isQuotientCoveringMap_freeQuotientProjection.finite_fiber
    freeQuotientProjection_degree (by norm_num : (2 : ℚ) ≠ 0) n

instance freeQuotient_rationalHomologyTwo_finite :
    Module.Finite ℚ (singularModuleHomology ℚ 2 FreeTorusQuotient) :=
  Module.Finite.of_surjective (singularModuleHomologyMap ℚ 2 freeQuotientProjection)
    (freeQuotient_rationalHomology_projection_surjective 2)

/-- The regular quotient contributes at most six rational second-homology dimensions. -/
theorem freeQuotient_rationalHomologyTwo_finrank_le :
    Module.finrank ℚ (singularModuleHomology ℚ 2 FreeTorusQuotient) ≤ 6 := by
  rw [← freeTorus_homologyTwo_finrank ℚ]
  exact LinearMap.finrank_le_finrank_of_surjective
    (freeQuotient_rationalHomology_projection_surjective 2)

end Smoothability.Kummer
