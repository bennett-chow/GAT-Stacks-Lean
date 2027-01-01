/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoThomClass
public import Smoothability.Topology.DiagonalFiberNeighborhood
public import Smoothability.Topology.DiagonalThomAction

/-! # The original mod-two diagonal class characterized by local point generators

The proved unique original tangent Thom class transports through actual diagonal excision.
It is the unique relative class whose restrictions along the original point-pair maps
`y ↦ (x,y)` generate each local group. Forgetting support gives the original absolute diagonal
class; its diagonal restriction is the actual tangent Euler image, and the two projection cup
actions agree. Diagonal-supported field cohomology vanishes below the manifold dimension.

This proves the compact mod-two case of Milnor--Stasheff, *Characteristic Classes*, Section 11,
Lemma 11.7 (pp. 123--124), with the Euler-image and projection-action identities. The slant
normalization of Lemma 11.9, dual-basis formula of Theorem 11.11, and Wu identity remain separate.
-/

public section

open Bundle CategoryTheory TauCeti Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The original canonical tangent Thom class transported through actual diagonal excision. -/
@[expose] def modTwoDiagonalThomClass :
    (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ E) :=
  (diagonalThomCohomologyEquiv I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E)).symm
      (modTwoThomClass E (TangentSpace I : M → Type))

/-- Diagonal excision sends the supported class to the canonical original tangent Thom class. -/
theorem diagonalThomCohomologyEquiv_modTwoDiagonalThomClass :
    diagonalThomCohomologyEquiv I M (ModuleCat.of (ZMod 2) (ZMod 2))
      (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E) (modTwoDiagonalThomClass I M) =
    modTwoThomClass E (TangentSpace I : M → Type) :=
  (diagonalThomCohomologyEquiv I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E)).apply_symm_apply _

/-- The actual neighborhood pullback sends the supported class to the actual tangent Thom class. -/
theorem diagonalThomPairMap_modTwoDiagonalThomClass :
    TopPair.singularCohomologyMap (diagonalThomPairMap I M) (Module.finrank ℝ E)
      (modTwoDiagonalThomClass I M) = modTwoThomClass E (TangentSpace I : M → Type) :=
  (diagonalThomCohomologyEquiv_apply I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E) _).symm.trans
      (diagonalThomCohomologyEquiv_modTwoDiagonalThomClass I M)

/-- Every original point-pair restriction of the supported diagonal class is a local generator. -/
theorem span_modTwoDiagonalThomClass_local (x : M) :
    Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap (diagonalPointPairMap M x)
      (Module.finrank ℝ E) (modTwoDiagonalThomClass I M))) = ⊤ := by
  apply (isThomClass_diagonalThomPairMap_iff I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (modTwoDiagonalThomClass I M)).mp _ x
  rw [diagonalThomPairMap_modTwoDiagonalThomClass]
  exact isThomClass_modTwoThomClass E (TangentSpace I)

/-- The original point-generator condition uniquely characterizes the supported diagonal class. -/
theorem eq_modTwoDiagonalThomClass
    (u : (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ E))
    (hu : ∀ x : M, Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
      (diagonalPointPairMap M x) (Module.finrank ℝ E) u)) = ⊤) :
    u = modTwoDiagonalThomClass I M := by
  apply (diagonalThomCohomologyEquiv I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E)).injective
  rw [diagonalThomCohomologyEquiv_modTwoDiagonalThomClass,
    diagonalThomCohomologyEquiv_apply]
  apply eq_modTwoThomClass
  exact (isThomClass_diagonalThomPairMap_iff I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) u).mpr hu

include I in
/-- There is exactly one original mod-two diagonal-supported class generating on all local pairs. -/
theorem existsUnique_diagonalThomClass_modTwo :
    ∃! u : (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ E),
      ∀ x : M, Submodule.span (ZMod 2) (Set.singleton (TopPair.singularCohomologyMap
        (diagonalPointPairMap M x) (Module.finrank ℝ E) u)) = ⊤ :=
  ⟨modTwoDiagonalThomClass I M, span_modTwoDiagonalThomClass_local I M,
    eq_modTwoDiagonalThomClass I M⟩

include I in
/-- Original field-valued cohomology supported on the diagonal vanishes below the dimension. -/
theorem subsingleton_diagonalCohomology_below_finrank (K : Type) [Field K]
    (n : ℕ) (hn : n < Module.finrank ℝ E) :
    Subsingleton ((TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) := by
  have hz := subsingleton_thomCohomology_of_compactSpace E (TangentSpace I : M → Type) K n hn
  exact ⟨fun a b => (diagonalThomCohomologyEquiv I M (ModuleCat.of K K)
    (ModuleCat.of K K) n).injective (@Subsingleton.elim _ hz _ _)⟩

/-- The original absolute diagonal class is obtained by forgetting the actual diagonal support. -/
@[expose] def modTwoDiagonalClass :
    singularModuleCohomology (ZMod 2) (Module.finrank ℝ E) (M × M) :=
  (TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ).singularCohomologyπ
    (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (Module.finrank ℝ E) (modTwoDiagonalThomClass I M)

/-- Restriction of the original diagonal class to the diagonal is the actual tangent Euler image. -/
theorem modTwoDiagonalClass_diagonal :
    singularModuleCohomologyMap (ZMod 2) (Module.finrank ℝ E)
      ((ContinuousMap.id M).prodMk (.id M)) (modTwoDiagonalClass I M) =
    eulerClass (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      E (TangentSpace I : M → Type) (Module.finrank ℝ E)
        (modTwoThomClass E (TangentSpace I)) :=
  diagonalThomCohomologyEquiv_symm_euler I M (ModuleCat.of (ZMod 2) (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ E) (modTwoThomClass E (TangentSpace I))

/-- The two original projection cup actions on the actual diagonal class agree. -/
theorem modTwoDiagonalClass_cup_fst_eq_snd (q n : ℕ) (h : Module.finrank ℝ E + q = n)
    (a : singularModuleCohomology (ZMod 2) q M) :
    singularModuleCup (ZMod 2) (Module.finrank ℝ E) q n h (modTwoDiagonalClass I M)
      (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.fst : C(M × M, M)) a) =
    singularModuleCup (ZMod 2) (Module.finrank ℝ E) q n h (modTwoDiagonalClass I M)
      (singularModuleCohomologyMap (ZMod 2) q (ContinuousMap.snd : C(M × M, M)) a) :=
  singularModuleCup_diagonal_fst_eq_snd I M (ZMod 2) (Module.finrank ℝ E) q n h
    (modTwoDiagonalThomClass I M) a

end Smoothability
