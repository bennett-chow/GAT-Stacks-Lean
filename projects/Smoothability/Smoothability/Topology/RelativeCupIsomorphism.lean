/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCup

/-! # Projection cup under isomorphisms of the original topological pairs

The pair isomorphism commutes with the specified maps to the same base. Thus its actual
cohomology isomorphism conjugates the two projection-cup maps, preserving bijectivity.
-/

public section
noncomputable section
open CategoryTheory
namespace Smoothability

variable (k : Type) [CommRing k] {P Q : TopPair.{0}} {B : TopCat.{0}}

/-- Bijectivity of projection cup is preserved and reflected by an actual pair isomorphism
that lies over the identity of the specified base. -/
theorem relativeSingularCup_projection_bijective_iff_of_iso
    (e : P ≅ Q) (f : P.fst ⟶ B) (g : Q.fst ⟶ B)
    (hfg : TopPair.Hom.fst e.hom ≫ g = f)
    (p q n : ℕ) (h : p + q = n)
    (u : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) :
    Function.Bijective (fun a : B.singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) q =>
      relativeSingularCup k P p q n h
        (TopPair.singularCohomologyMap e.hom p u)
        (TopCat.singularCohomologyMap f q a)) ↔
    Function.Bijective (fun a : B.singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) q =>
      relativeSingularCup k Q p q n h u
        (TopCat.singularCohomologyMap g q a)) := by
  let c := ((TopPair.singularCohomologyFunctor (ModuleCat.of k k) k
    (ModuleCat.of k k) n).mapIso e.op).toLinearEquiv
  let φ := fun a : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q =>
    relativeSingularCup k P p q n h (TopPair.singularCohomologyMap e.hom p u)
      (TopCat.singularCohomologyMap f q a)
  let ψ := fun a : B.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q =>
    relativeSingularCup k Q p q n h u (TopCat.singularCohomologyMap g q a)
  have hc (a) : φ a = c (ψ a) := by
    have hn := relativeSingularCup_naturality k P e.hom p q n h u
      (TopCat.singularCohomologyMap g q a)
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hfg] at hn
    exact hn
  change Function.Bijective φ ↔ Function.Bijective ψ
  constructor
  · intro hφ
    constructor
    · intro a b hab
      apply hφ.1
      rw [hc, hc, hab]
    · intro u
      obtain ⟨a, ha⟩ := hφ.2 (c u)
      exact ⟨a, c.injective ((hc a).symm.trans ha)⟩
  · intro hψ
    constructor
    · intro a b hab
      apply hψ.1
      apply c.injective
      rw [← hc, ← hc]
      exact hab
    · intro v
      obtain ⟨a, ha⟩ := hψ.2 (c.symm v)
      refine ⟨a, ?_⟩
      rw [hc, ha]
      exact c.apply_symm_apply v

end Smoothability
