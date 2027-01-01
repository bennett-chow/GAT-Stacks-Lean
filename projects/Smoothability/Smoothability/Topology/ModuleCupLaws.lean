/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupPairing
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Ring-valued laws for the original singular cup product -/

public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace Smoothability
variable (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pullback along the actual continuous map preserves the original cup product. -/
theorem singularModuleCohomologyMap_cup (f : C(X, Y)) (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology k p Y) (b : singularModuleCohomology k q Y) :
    singularModuleCohomologyMap k n f (singularModuleCup k p q n h a b) =
      singularModuleCup k p q n h
        (singularModuleCohomologyMap k p f a) (singularModuleCohomologyMap k q f b) :=
  (TopCat.singularCup_naturality (TopCat.ofHom f) k
    (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom p q n h a b).symm

/-- The actual singular cup product is associative, retaining its original graded carriers. -/
theorem singularModuleCup_assoc {p q r m m' n : ℕ}
    (h₁₂ : p + q = m) (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X)
    (c : singularModuleCohomology k r X) :
    singularModuleCup k m r n h (singularModuleCup k p q m h₁₂ a b) c =
      singularModuleCup k p m' n h' a (singularModuleCup k q r m' h₂₃ b c) := by
  exact TopCat.singularCup_assoc (TopCat.of X) k
    (u₁₂ := (λ_ (ModuleCat.of k k)).inv) (u := (λ_ (ModuleCat.of k k)).inv)
    (u₂₃ := (λ_ (ModuleCat.of k k)).inv) (u' := (λ_ (ModuleCat.of k k)).inv) (by monoidal)
    (μ₁₂ := (λ_ (ModuleCat.of k k)).hom) (μ := (λ_ (ModuleCat.of k k)).hom)
    (μ₂₃ := (λ_ (ModuleCat.of k k)).hom) (μ' := (λ_ (ModuleCat.of k k)).hom) (by monoidal)
    h₁₂ h h₂₃ h' a b c

/-- Graded commutativity is proved for the original Alexander--Whitney product, using its
actual Koszul-braiding homotopy; symmetry is not imposed on the cochain diagonal. -/
theorem singularModuleCup_gradedComm {p q n : ℕ} (h : p + q = n)
    (a : singularModuleCohomology k p X) (b : singularModuleCohomology k q X) :
    singularModuleCup k q p n (by omega) b a =
      ((-1 : ℤ) ^ (p * q)) • singularModuleCup k p q n h a b := by
  exact TopCat.singularCup_gradedComm_tensorUnit (TopCat.of X) k
    (μ := (λ_ (ModuleCat.of k k)).hom)
    (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal,
      Iso.hom_inv_id_assoc]) h a b

end Smoothability
