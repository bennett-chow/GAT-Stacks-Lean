/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Finite-cover transfer on the actual singular homology functor -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

variable {k : Type} [CommRing k] {E B : TopCat} {p : E ⟶ B}

/-- The ordinary homology map induced by the actual simplex-lifting transfer. -/
@[expose] def singularHomologyTransfer (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) :
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj B) ⟶
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj E) :=
  HomologicalComplex.homologyMap (hp.singularTransfer hfin (ModuleCat.of k k)) n

/-- Transfer followed by projection is exactly the covering degree. -/
theorem singularHomologyTransfer_comp_map (hp : IsCoveringMap p)
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) :
    singularHomologyTransfer (k := k) hp hfin n ≫
      ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p =
        d • 𝟙 _ :=
  hp.homologyMap_singularTransfer_comp_homologyMap hfin (ModuleCat.of k k) hd n

/-- Over a field in which the covering degree is nonzero, actual homology projects surjectively. -/
theorem singularHomologyMap_surjective_of_covering {k : Type} [Field k]
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ}
    (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (hk : (d : k) ≠ 0) (n : ℕ) :
    Function.Surjective
      (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p).hom := by
  intro b
  have h := ConcreteCategory.congr_hom (singularHomologyTransfer_comp_map hp hfin hd n) b
  change ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p
    (singularHomologyTransfer hp hfin n b) = d • b at h
  refine ⟨(d : k)⁻¹ • singularHomologyTransfer hp hfin n b, ?_⟩
  rw [map_smul, h, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- Vanishing homology upstairs descends through a finite covering of invertible degree. -/
theorem singularHomology_subsingleton_of_covering {k : Type} [Field k]
    (hp : IsCoveringMap p) (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) {d : ℕ}
    (hd : ∀ b, Nat.card (p ⁻¹' {b}) = d) (hk : (d : k) ≠ 0) (n : ℕ)
    [Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj E)] :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).obj B) :=
  (singularHomologyMap_surjective_of_covering hp hfin hd hk n).subsingleton

variable {G : Type*} [Group G] [Fintype G] [MulAction G E]

/-- Projection followed by transfer is the sum of the actual deck transformations on homology. -/
theorem singularHomologyMap_comp_transfer (hG : IsQuotientCoveringMap p G) (n : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p ≫
      singularHomologyTransfer hG.isCoveringMap hG.finite_fiber n =
        ∑ g : G, ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
          (TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (hG.chainComplexMap_comp_singularTransfer (ModuleCat.of k k))
  rw [HomologicalComplex.homologyMap_comp] at h
  have hsum := (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).map_sum
    (fun g : G => SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom ⟨(g • ·), hG.continuous_const_smul g⟩))
      (ModuleCat.of k k)) Finset.univ
  exact h.trans hsum

end Smoothability
