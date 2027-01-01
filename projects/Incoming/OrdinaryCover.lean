/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted audit of the ordinary topology in the Chow–Lu incoming proof.
-/
import ProjectiveComplexPoints

/-! # Compare a finite affine presentation cover with the full ordinary topology

Use the exact side module recorded in the #2175 handoff, without a replacement
point carrier or a separate choice of topology. The cover is algebraic.
-/

open AlgebraicGeometry CategoryTheory Topology
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints

namespace MMPCheck.Projective

local notation "S" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} (s : X ⟶ S) {N : ℕ} (A : Fin N → Type)
  [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]
  (hj : ∀ i, j i ≫ s = Spec.algebraMap ℂ (A i))
  (n r : Fin N → ℕ)
  (P : ∀ i, Algebra.Presentation ℂ (A i) (Fin (n i)) (Fin (r i)))
  (hc : ∀ x : X, ∃ i, x ∈ Set.range (j i))

include hc in
/-- Every finite cover by presented affine opens computes the ordinary
topology, because *all* other affine charts are continuous into this cover. -/
theorem ordinary_eq_family :
    ordinaryTopology s = familyFinalTopology s A j hj n r P := by
  apply le_antisymm
  · unfold ordinaryTopology
    apply sSup_le
    rintro t ⟨B, c, ht⟩
    let := c.toAlgebra
    obtain ⟨m, k, Q, g, hg, _, rfl⟩ := ht
    exact (affine_to_family_continuous s A j hj n r P hc Q g hg).coinduced_le
  · intro V hV
    apply (family_isOpen_iff s A j hj n r P V).mpr
    intro i
    have h : TopologicalSpace.coinduced (coverPointMap s (j i) (hj i))
        (affineTopology (P i)) ≤ ordinaryTopology s := by
      unfold ordinaryTopology
      apply le_sSup
      refine ⟨CommRingCat.of (A i), algebraMap ℂ (A i), ?_⟩
      rw [toAlgebra_algebraMap]
      exact ⟨n i, r i, P i, j i, hj i, inferInstance, rfl⟩
    exact h V hV

include hc in
/-- The actual chart into the ordinary topology is an open embedding. -/
theorem ordinary_chart (i : Fin N) :
    @IsOpenEmbedding _ _ (affineTopology (P i)) (ordinaryTopology s)
      (coverPointMap s (j i) (hj i)) := by
  rw [ordinary_eq_family s A j hj n r P hc]
  exact family_chart_isOpenEmbedding s A j hj n r P i

/-- Consume the original #2175 proposition verbatim. -/
theorem cover_topology : CoverTopologyStatement := by
  intro X s _ N A _ _ j _ hj n r P hc
  exact ordinary_eq_family s A j hj n r P hc

end MMPCheck.Projective
