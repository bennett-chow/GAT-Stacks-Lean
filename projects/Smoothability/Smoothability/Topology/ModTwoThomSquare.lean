/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeModTwoSquareFour
public import Smoothability.Topology.ModTwoDiagonalClass
/-! # The original relative square under actual tangent-to-diagonal excision. -/
public section
open Bundle CategoryTheory TauCeti Set
open scoped Manifold ContDiff
noncomputable section
namespace Smoothability
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "D" => TopPair.ofSubset (X := TopCat.of (M × M)) (diagonal M)ᶜ
local notation "T" => thomPair E (TangentSpace I : M → Type)

/-- The canonical original tangent Thom class with its degree fixed explicitly at four. -/
@[expose] def modTwoTangentThomClassFour (hE : Module.finrank ℝ E = 4) :
    (T).singularCohomology R (ZMod 2) R 4 :=
  hE ▸ modTwoThomClass E (TangentSpace I : M → Type)

theorem diagonalThomCohomologyEquiv_relativeSqTwoFour
    (a : (D).singularCohomology R (ZMod 2) R 4) :
    diagonalThomCohomologyEquiv I M R R 6 (relativeSqTwoFour D a) =
      relativeSqTwoFour T (diagonalThomCohomologyEquiv I M R R 4 a) := by
  exact (relativeSqTwoFour_natural T (diagonalThomPairMap I M) a).symm

theorem diagonalThomCohomologyEquiv_four_modTwoDiagonalThomClass
    (hE : Module.finrank ℝ E = 4) :
    diagonalThomCohomologyEquiv I M R R 4 (hE ▸ modTwoDiagonalThomClass I M) =
      hE ▸ modTwoThomClass E (TangentSpace I : M → Type) := by
  have hc (n m : ℕ) (h : n = m) (a : (D).singularCohomology R (ZMod 2) R n) :
      diagonalThomCohomologyEquiv I M R R m (h ▸ a) =
        h ▸ diagonalThomCohomologyEquiv I M R R n a := by
    subst m
    rfl
  rw [hc, diagonalThomCohomologyEquiv_modTwoDiagonalThomClass]

theorem relativeSqTwoFour_modTwoDiagonalThomClass (hE : Module.finrank ℝ E = 4) :
    diagonalThomCohomologyEquiv I M R R 6
      (relativeSqTwoFour D (hE ▸ modTwoDiagonalThomClass I M)) =
    relativeSqTwoFour T (hE ▸ modTwoThomClass E (TangentSpace I : M → Type)) := by
  rw [diagonalThomCohomologyEquiv_relativeSqTwoFour,
    diagonalThomCohomologyEquiv_four_modTwoDiagonalThomClass]

theorem singularSqTwoFour_modTwoDiagonalClass (hE : Module.finrank ℝ E = 4) :
    singularSqTwoFour (M × M) (hE ▸ modTwoDiagonalClass I M) =
      (D).singularCohomologyπ R (ZMod 2) R 6
        (relativeSqTwoFour D (hE ▸ modTwoDiagonalThomClass I M)) := by
  have hc (n m : ℕ) (h : n = m) (a : (D).singularCohomology R (ZMod 2) R n) :
      (D).singularCohomologyπ R (ZMod 2) R m (h ▸ a) =
        h ▸ (D).singularCohomologyπ R (ZMod 2) R n a := by
    subst m
    rfl
  rw [relativeSqTwoFour_forget, hc]
  rfl

theorem singularSqTwoFour_modTwoDiagonalClass_eq_zero_of_thom_square_zero
    (hE : Module.finrank ℝ E = 4)
    (h : relativeSqTwoFour T (hE ▸ modTwoThomClass E (TangentSpace I : M → Type)) = 0) :
    singularSqTwoFour (M × M) (hE ▸ modTwoDiagonalClass I M) = 0 := by
  have hr : relativeSqTwoFour D (hE ▸ modTwoDiagonalThomClass I M) = 0 := by
    apply (diagonalThomCohomologyEquiv I M R R 6).injective
    rw [map_zero, relativeSqTwoFour_modTwoDiagonalThomClass, h]
  rw [singularSqTwoFour_modTwoDiagonalClass, hr, map_zero]
  rfl
end Smoothability
