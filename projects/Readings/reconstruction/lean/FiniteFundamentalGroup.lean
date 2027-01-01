/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-!
# The finite fundamental group branch in Figure 15.4

The factor labels are positions in the connected-sum list. Thus two copies of
the same spherical space form are counted separately. The argument applies to
arbitrary closed oriented three-manifold summands.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum L).Carrier)
    (p : M) (x : (i : Fin L.length) → (L.get i).Carrier)

include d

/-- Transport along the reconstruction diffeomorphism, then apply van Kampen
to the same list of summands. -/
private theorem fundamentalGroup_equiv_summand_coprod :
    Nonempty (FundamentalGroup M p ≃*
      Monoid.CoprodI (fun i : Fin L.length => FundamentalGroup (L.get i).Carrier (x i))) := by
  obtain ⟨vanKampen⟩ := fundamentalGroup_finiteConnectedSum_freeProduct L x (d p)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    p (d p) rfl).trans vanKampen⟩

/-- If the parent group is finite and summand `i` has a nontrivial group,
every other summand `j` has trivial fundamental group. -/
theorem subsingleton_fundamentalGroup_other_summand_of_finite
    [Finite (FundamentalGroup M p)]
    (i : Fin L.length) [Nontrivial (FundamentalGroup (L.get i).Carrier (x i))]
    (j : Fin L.length) (hji : j ≠ i) :
    Subsingleton (FundamentalGroup (L.get j).Carrier (x j)) := by
  let G (k : Fin L.length) := FundamentalGroup (L.get k).Carrier (x k)
  obtain ⟨e⟩ := fundamentalGroup_equiv_summand_coprod L d p x
  let : Finite (Monoid.CoprodI G) := Finite.of_equiv _ e.toEquiv
  -- Two nonidentity letters from distinct factors give reduced words of length 2n.
  exact GC.Group.finite_coprodI_other_subsingleton G i j hji

/-- If the parent group is also nontrivial, one summand carries the whole group
up to isomorphism, and every other summand has trivial group. -/
theorem exists_summand_fundamentalGroup_equiv_of_finite_nontrivial
    [Finite (FundamentalGroup M p)] [Nontrivial (FundamentalGroup M p)] :
    ∃ i : Fin L.length, Nontrivial (FundamentalGroup (L.get i).Carrier (x i)) ∧
      Nonempty (FundamentalGroup (L.get i).Carrier (x i) ≃* FundamentalGroup M p) ∧
      ∀ j : Fin L.length, j ≠ i → Subsingleton (FundamentalGroup (L.get j).Carrier (x j)) := by
  let G (k : Fin L.length) := FundamentalGroup (L.get k).Carrier (x k)
  obtain ⟨e⟩ := fundamentalGroup_equiv_summand_coprod L d p x
  let : Finite (Monoid.CoprodI G) := Finite.of_equiv _ e.toEquiv
  let : Nontrivial (Monoid.CoprodI G) := e.symm.toEquiv.nontrivial
  obtain ⟨i, hi, hsurj⟩ := GC.Group.finite_coprodI_exists_surjective_factor G
  let : Nontrivial (G i) := hi
  -- With all other groups trivial, the inclusion of factor i is also surjective.
  let inclusion : G i ≃* Monoid.CoprodI G :=
    MulEquiv.ofBijective Monoid.CoprodI.of ⟨Monoid.CoprodI.of_injective i, hsurj⟩
  exact ⟨i, hi, ⟨inclusion.trans e.symm⟩, GC.Group.finite_coprodI_other_subsingleton G i⟩

end DifferentialGeometry.Topology
