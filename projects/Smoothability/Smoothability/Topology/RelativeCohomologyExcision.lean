/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyMayerVietoris
public import TauCeti.AlgebraicTopology.Singular.Excision

/-! # Excision for relative cohomology with projective chain coefficients -/

public section
noncomputable section

open CategoryTheory Topology

universe w

namespace Smoothability

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- An actual topological homology equivalence induces the original cohomology isomorphism. -/
theorem isIso_topPairCohomologyMap_of_homology {P Q : TopPair.{w}} (f : P ⟶ Q)
    (hf : ∀ n, IsIso (TopPair.singularHomologyMap f R n)) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  isIso_relativeCohomologyMap_of_homology R M (TopPair.toSSetPair.map f) hf n

/-- Restriction to an open neighbourhood of a closed support is an actual cohomology isomorphism. -/
theorem isIso_relativeCohomologyMap_excision {X : TopCat.{w}} {U K : Set X}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.excisionMap U Kᶜ) n) :=
  isIso_topPairCohomologyMap_of_homology R M _
    (TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset R hU hK hKU) n

end Smoothability
