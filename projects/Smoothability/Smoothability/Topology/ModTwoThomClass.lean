/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FiniteThomDetection

/-! # The unique mod-two Thom class of an original compact-base real vector bundle

The canonical class is selected from the proved unique-existence theorem. Its actual fibre
restriction generates, that condition characterizes it, and pullback through the original
map of Thom pairs sends it to the canonical class of the original pullback bundle.
-/

public section

open Bundle CategoryTheory TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability
variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The unique original mod-two Thom class of a finite-rank real bundle over a compact base. -/
@[expose] def modTwoThomClass : (thomPair F E).singularCohomology
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (Module.finrank ℝ F) :=
  (existsUnique_isThomClass_modTwo_of_compactSpace F E).exists.choose

/-- The canonical class generates on every original fibre. -/
theorem isThomClass_modTwoThomClass : IsThomClass F E (modTwoThomClass F E) :=
  (existsUnique_isThomClass_modTwo_of_compactSpace F E).exists.choose_spec

/-- The original fibre-generator condition characterizes the canonical class. -/
theorem eq_modTwoThomClass
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F)) (hu : IsThomClass F E u) : u = modTwoThomClass F E :=
  (existsUnique_isThomClass_modTwo_of_compactSpace F E).unique hu
    (isThomClass_modTwoThomClass F E)

/-- The canonical mod-two Thom class is natural for actual pullback bundles over compact bases. -/
theorem modTwoThomClass_pullback {B' : Type} [TopologicalSpace B'] [CompactSpace B']
    (f : C(B', B)) :
    TopPair.singularCohomologyMap (pullbackThomPairMap F E f) (Module.finrank ℝ F)
      (modTwoThomClass F E) = modTwoThomClass F ((⇑f) *ᵖ E) := by
  apply eq_modTwoThomClass
  exact IsThomClass.pullback f (isThomClass_modTwoThomClass F E)

end Smoothability
