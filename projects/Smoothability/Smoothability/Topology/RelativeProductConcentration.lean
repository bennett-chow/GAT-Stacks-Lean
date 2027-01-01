/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic

/-! # Relative product concentration and trivial-bundle vanishing

If a pair has no homology below degree n, its product with an arbitrary space has degree-n
homology given by the original cross product from H₀ of the space and Hₙ of the pair. In
particular, the actual pair `(B × E, B × (E \ {0}))` has no homology or field-valued cohomology
below the real dimension of E. This is the vanishing part of the trivial-bundle calculation in
Milnor--Stasheff, *Characteristic Classes*, Section 10, Lemma 10.1 and Theorem 10.2.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology
open scoped TensorProduct
noncomputable section
namespace Smoothability

variable (k : Type) [CommRing k]

/-- The bottom surviving summand is the whole graded tensor product in that degree. -/
theorem isIso_gradedTensor_bottom (A B : ℕ → ModuleCat.{0} k) (n : ℕ)
    (hB : ∀ q < n, Subsingleton (B q)) :
    IsIso (GradedObject.Monoidal.ιTensorObj A B 0 n n (Nat.zero_add n)) := by
  classical
  let i := GradedObject.Monoidal.ιTensorObj A B 0 n n (Nat.zero_add n)
  let r : GradedObject.Monoidal.tensorObj A B n ⟶ A 0 ⊗ B n :=
    GradedObject.Monoidal.tensorObjDesc (fun p q h => by
      by_cases hp : p = 0
      · subst p
        have hq : q = n := by omega
        subst q
        exact 𝟙 _
      · exact 0)
  have hi : i ≫ r = 𝟙 _ := by
    simp [i, r]
  have : IsSplitMono i := IsSplitMono.mk' ⟨r, hi⟩
  have : Epi i := by
    apply (Preadditive.epi_iff_cancel_zero i).mpr
    intro V f hf
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q h
    by_cases hp : p = 0
    · subst p
      have hq : q = n := by omega
      subst q
      simpa [i] using hf
    · have := hB q (by omega)
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      ext a b
      rw [Subsingleton.elim b 0]
      simp
  exact isIso_of_mono_of_epi i

variable (X : TopCat.{0}) (P : TopPair.{0})

/-- If the pair has no homology below n, the degree n cross product is an isomorphism. -/
theorem isIso_relativeModuleHomologyCross_zero [IsSemisimpleRing k] (n : ℕ)
    (hP : ∀ q < n, Subsingleton (relativeModuleHomology k P q)) :
    IsIso (ModuleCat.ofHom (relativeModuleHomologyCross k X P 0 n n (Nat.zero_add n))) := by
  rw [← ι_relativeHomologyKunnethUnit]
  have := isIso_gradedTensor_bottom k (fun p => singularModuleHomology k p X)
    (fun q => relativeModuleHomology k P q) n hP
  have := isIso_relativeHomologyKunnethUnit k X P n
  infer_instance

/-- Relative product cohomology vanishes when the pair's homology vanishes through the degree. -/
theorem subsingleton_relativeModuleCohomology_prod (K : Type) [Field K] (n : ℕ)
    (hP : ∀ q ≤ n, Subsingleton (relativeModuleHomology K P q)) :
    Subsingleton ((topPairProdLeft X P).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  have := subsingleton_relativeModuleHomology_prod K X P n hP
  exact (relativeModuleEvaluationEquiv K (topPairProdLeft X P) n).injective.subsingleton

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Original relative homology of a trivial vector bundle vanishes below its rank. -/
theorem subsingleton_trivialThomPair_homology [IsSemisimpleRing k] (q : ℕ)
    (hq : q < Module.finrank ℝ E) :
    Subsingleton (relativeModuleHomology k
      (topPairProdLeft X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))) q) := by
  apply subsingleton_relativeModuleHomology_prod k X _ q
  intro j hj
  exact ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularHomology_complSingleton_of_ne (ModuleCat.of k k)
      (OpenPartialHomeomorph.refl E) (x := 0) (by trivial) rfl (by omega))

/-- Original relative cohomology of a trivial vector bundle vanishes below its rank. -/
theorem subsingleton_trivialThomPair_cohomology (K : Type) [Field K] (q : ℕ)
    (hq : q < Module.finrank ℝ E) :
    Subsingleton
      ((topPairProdLeft X (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E)))).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) q) := by
  have := subsingleton_trivialThomPair_homology K X E q hq
  exact (relativeModuleEvaluationEquiv K _ q).injective.subsingleton

end Smoothability
